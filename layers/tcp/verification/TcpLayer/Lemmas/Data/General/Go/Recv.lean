import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Text
import TcpLayer.Lemmas.Data.General.Go.Text.OffNext
import TcpLayer.Lemmas.Data.General.Go.Text.Fin
/-! # TcpLayerTopDataGeneralGo: the receive tail of the slice (open and zero window) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive side after a FIN with no text at RCV.NXT on a kept row** (`KeptFin`): the FIN-free
run's row `c0` (`ArriveTextOpenPost`, `KeptOffNextPost`), then `hold_fin` at the FIN's place with the
ACK bit set to `ao` (`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`): the row
keeps the old FIN, none, or the segment's FIN below the old one with every held position below it
(RFC 9293 section 3.10.7.4); the receive-side clauses follow from
`TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin_fin`. -/
theorem receive_kept_fin_hold (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (withFin : x.seg.header.flags.fin = true)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (edgeBound : c.recv.edge.val < seq.LIMIT.val)
    (queueHistory : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (sync : RcvSyncAt lwE c a p) (buffer : RecvBufAt lwB c a p dl) (early : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (notAtNext : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (backing : ∃ run ∈ boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val)
    (offNext : c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (finNotNext : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c.recv.next.val)
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      (keptPeerFin final).toList)
    (post0 : ArriveTextOpenPost lwB lwE c c0 (TcpLayerTopCloseArriveFinTake.finFree sg) bytes)
    (koff0 : KeptOffNextPost lwE c c0 (TcpLayerTopCloseArriveFinTake.finFree sg))
    (ao : Bool) (finU : U64) (hfinv : finU.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val)
    (hhold : arrive.Conn.hold_fin iR iM eR eM { c0 with incarnation.ack_owed := ao } finU = ok final)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + dl) :
    RcvSyncAt lwE final a (p ++ [.received x]) ∧
    RecvBufAt lwB final a (p ++ [.received x]) dl ∧ RecvEarlyAt lwB lwE final a (p ++ [.received x]) := by
  obtain ⟨n0, -, -, marker0, newBelow0, -⟩ := koff0 kept
  have hpost := post0
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost, TcpLayerTopCloseArriveFinTake.finFree] at htake
  obtain ⟨-, -, -, -, -, -, hlen', hruns', -, -, -, -, -, -, -, -, -, -, hb1sub, hold, -,
    hb1bytes⟩ := htake
  have edge0 : c0.recv.edge = c.recv.edge := by rw [heq]
  have fin0 : c0.recv.fin = c.recv.fin := by rw [heq]
  have irs0 : c0.recv.irs = c.recv.irs := by rw [heq]
  have len0 : c0.recv_buffer.len = c.recv_buffer.len := by
    apply UScalar.eq_of_val_eq
    rw [hlen', n0]
    simp
  have runs0 : RunsInv lwE c0.early c.recv.next.val c.recv.edge.val := by rw [← n0]; exact hruns'
  have oldCap := TcpLayerTopDataGeneralGoTextOffNext.kept_board_below lwB lwE oldFin kept span
    queueHistory sync early runs backing
  have heldCap : ∀ q, inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q →
      q < c.recv_cold.early_fin.val := by
    intro q h
    by_cases old : inBoard (boardOf (lwE.view c.early.rows) c.early.len) q
    · exact oldCap q old
    · exact newBelow0 q h old
  have hlenY : c0.early.len.val ≤ (lwE.view c0.early.rows).length := runs0.len_le
  obtain ⟨final', hhold', hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
    { c0 with incarnation.ack_owed := ao } finU hlenY
  rw [hhold] at hhold'
  obtain rfl := TcpLayerArrive.ok_inj hhold'
  have hfar : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
  have kf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have kf2 : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have n0v : c0.recv.next.val = c.recv.next.val := by rw [n0]
  have e0v : c0.recv.edge.val = c.recv.edge.val := by rw [edge0]
  -- What every case shares: the receive variables, the ring and the board's origin.
  have common : ∀ (rows : E) (len : Usize),
      (∀ q, inBoard (boardOf (lwE.view rows) len) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q) →
      final.recv_buffer = c0.recv_buffer → final.recv = c0.recv → final.early.rows = rows →
      final.early.len = len →
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        inBoard (boardOf (lwE.view c.early.rows) c.early.len) q ∨
          (max (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧ q < min (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val)) ∧
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q → q < c.recv_cold.early_fin.val) ∧
      (∀ k, k < c.recv_buffer.len.val →
        ringByteAt lwB final.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        ringByteAt lwB final.recv_buffer (final.recv_buffer.len.val + (q - final.recv.next.val)) =
          if inBoard (boardOf (lwE.view c.early.rows) c.early.len) q then
            ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))
          else UInt8.ofNat (bytes.val.getD (sg.at.val + (q - TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val)) 0#u8).val) := by
    intro rows len sub hb hr hrows hlen
    rw [hrows, hlen]
    refine ⟨fun q h => hb1sub q (sub q h), fun q h hn => newBelow0 q (sub q h) hn, ?_, ?_⟩
    · intro k hk; rw [hb]; exact hold k hk
    · intro q h
      rw [hb, hr]
      exact hb1bytes q (sub q h)
  have call := fun (h1 : final.recv.next = c.recv.next) (h2 : final.recv.edge = c.recv.edge)
      (h3 : final.recv.irs = c.recv.irs) (h4 : final.recv.fin = c.recv.fin)
      (h5 : final.recv_buffer.len = c.recv_buffer.len)
      (h6 : RunsInv lwE final.early c.recv.next.val c.recv.edge.val) =>
    TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin_fin lwB lwE hseg hdata
      noSyn withFin verdict action rxNext receiveWindow peer establishedAfter oldFin kept liftable
      span edgeBound queueHistory sync buffer early runs notAtNext backing offNext outputQueue
      h1 h2 h3 h4 h5 h6 finNotNext
  rcases hcases with ⟨hY, reason⟩ |
    ⟨hlo, hhi, hnk, index, run, hidx, hget, hend, hbefore,
      ⟨hstart, tbl, n, hn, hview, hc3⟩ | ⟨hstart, mask, -, hc3⟩⟩
  · -- the FIN ignored: the FIN-free row up to its ACK bit
    subst hY
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common c0.early.rows c0.early.len (fun _ h => h) rfl rfl rfl rfl
    refine call n0 edge0 irs0 fin0 len0 runs0 ?_ ?_ hf1 hf2 hf3 hf4 urgent
    · rcases marker0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro h1 h2 q hq
      rw [hfinv] at reason
      change TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c0.recv.next.val ∨ c0.recv.edge.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∨
        (c0.recv.next.val ≤ c0.recv_cold.early_fin.val ∧
          c0.recv_cold.early_fin.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∨
        (∀ k (h : k < (lwE.view c0.early.rows).length), k < c0.early.len.val →
          ((lwE.view c0.early.rows).val[k]'h).«end».val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) at reason
      rcases reason with r | r | ⟨-, r⟩ | r
      · omega
      · omega
      · rcases marker0 with h | h
        · rw [h] at r; omega
        · rw [h] at r; omega
      · exact TcpLayerTopDataGeneralGoTextFin.inBoard_below (l := (lwE.view c0.early.rows).val)
          (len := c0.early.len.val) r hq
  · -- the FIN kept at the run reaching it, the run cut there
    subst hc3
    have sub : ∀ q, inBoard (boardOf (lwE.view tbl) n) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q ∧ q < finU.val := by
      intro q hq
      exact TcpLayerTopDataGeneralGoTextFin.inBoard_cut (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hlenY hget rfl hview hend hbefore hn hq
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common tbl n (fun q h => (sub q h).1) rfl rfl rfl rfl
    have runsF := (runsInv_cut lwE hidx hget hstart hend hn hview runs0).1
    -- the run reaching the FIN lies below the old FIN
    have hil : index.val < (lwE.view c0.early.rows).val.length := by
      change index.val < (lwE.view c0.early.rows).length
      have h1 := runs0.len_le
      have h2 : index.val < c0.early.len.val := hidx
      omega
    have hrunEq : (lwE.view c0.early.rows).val[index.val]'hil = run := by
      rw [List.getElem?_eq_getElem hil] at hget
      exact Option.some.inj hget
    have runIn : inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) (run.«end».val - 1) := by
      refine ⟨_, TcpLayerTopDataGeneralGoTextFin.getElem_mem_take_map (len := c0.early.len.val) hil
        hidx, ?_, ?_⟩ <;> rw [hrunEq] <;> dsimp only <;> omega
    have runBelow := heldCap _ runIn
    refine call n0 edge0 irs0 fin0 len0 runsF ?_ ?_ hf1 hf2 hf3 hf4 urgent
    · by_cases hlt : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv_cold.early_fin.val
      · exact Or.inr (Or.inr ⟨hfinv, by rw [← hfinv]; change c0.recv.next.val < finU.val at hlo; omega, hlt⟩)
      · left
        apply UScalar.eq_of_val_eq
        show finU.val = _
        omega
    · intro h1 h2 q hq
      have := (sub q hq).2
      omega
  · -- the runs from the FIN dropped, no FIN kept
    subst hc3
    have hlen0' : index.val ≤ c0.early.len.val := Nat.le_of_lt hidx
    have sub : ∀ q, inBoard (boardOf (lwE.view c0.early.rows) index) q →
        inBoard (boardOf (lwE.view c0.early.rows) c0.early.len) q ∧ q < finU.val := by
      intro q hq
      exact TcpLayerTopDataGeneralGoTextFin.inBoard_prefix (l := (lwE.view c0.early.rows).val)
        (len := c0.early.len.val) hidx hbefore hq
    obtain ⟨hf1, hf2, hf3, hf4⟩ := common c0.early.rows index (fun q h => (sub q h).1) rfl rfl rfl rfl
    refine call n0 edge0 irs0 fin0 len0 (runsInv_prefix lwE index hlen0' runs0)
      (Or.inr (Or.inl rfl)) ?_ hf1 hf2 hf3 hf4 urgent
    intro h1 h2 q hq
    have := (sub q hq).2
    omega

#print axioms receive_kept_fin_hold

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN, for
every receive geometry the tail keeps ESTABLISHED (`TailGeometry`): a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds
and, on a row that keeps the peer's FIN ahead of RCV.NXT, that FIN's
sequence number (`keptPeerFin`), the CE mark taken when ECN is on and RTT
sample `samp`; that decision meets `RecvOk`, `c6` meets the receive-side
clauses against the log with the arrival appended, and the run ends in `c'`
as `aogw_go_tail` reads it. A kept FIN reads the log's history
(`ValidTraceUntimed`). -/
theorem go_slice_recv_tail_accept (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : rxVerd c arv.segment = .accept)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (TcpLayerTopDataGeneralGoTakesText.TextIss c →
          established inc.agreed (inc.proto ++ [.received x]) = true) ∧
        (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
          ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg ∧
        TextStageFrame lwB lwE c5 c6) ∧
      reply = .None ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  -- The run after the ACK check.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, hw1, hw2, hw3, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  obtain ⟨hrep, hcl, hncl⟩ := htail hA
  refine ⟨c5, c6, hc6, hkeep, ⟨hw1, hw2, hw3⟩, ?_, hrep, hcl, hncl⟩
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt lwB lwE c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsMin := hruns
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  -- The log is synchronized (`phase_eq`): established, or the peer's SYN taken and our FIN sent
  -- (FIN-WAIT-1 at SND.UNA = ISS); the receive reads only that.
  have hsyncP := TcpLayerTopDataGeneralGoTextOpen.sync_of_takesText hm hest
  have hsyncAll := fun y => TcpLayerTopDataGeneralGoTextOpen.synchronized_after inc.agreed
    inc.proto y env.peer_syn hsyncP
  -- Established after the receive when our SYN is acknowledged.
  have hestAll : TcpLayerTopDataGeneralGoTakesText.TextIss c →
      ∀ y : Rx, established inc.agreed (inc.proto ++ [.received y]) = true := by
    intro hkiss y
    have hiu : c.send.iss.val < c.send.una.val := by
      have h1 := env.iss_le_una
      rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
      · exact h
      · by_cases he : c.state = .Established
        · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
          rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0
        · exact absurd (hkiss he) (by omega)
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hrecv6 : c'.recv = c6.recv := by
    by_cases hc : c6.state = .Closed
    · rw [hcl hc]
    · obtain ⟨u, -, h⟩ := hncl hc
      rw [h]
  have stageMask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
    (hc5a hA) hc5b
  obtain ⟨frame6, -, -, -, -, -, -, -, -, -, -, -, deferred6, geometry6, backed6, -, mark6⟩ := go_text_stage_any lwB lwE hm hest h5recv
    (h5st.takesText hest) stageRing stageRuns stageFin stageMask hwf hruns hroom hle hedge hrfin hsyn0
    (fin0_any hseg hfin hrecv6) hbytes
    hgeometry hc6
  have core :
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        ReceiveQueueOk inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
          ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg) := by
    have state6 : c6.state = c5.state := by
      have h := congrArg (fun r : conn.Conn B E => r.state) frame6
      simpa using h
    have irs6 : c6.recv.irs = c5.recv.irs := by
      have h := congrArg (fun r : conn.Conn B E => r.recv.irs) frame6
      simpa using h
    by_cases hkf : TcpLayerArrive.KeptFin c ∧ arv.segment.header.flags.fin = true
    · -- A FIN the run leaves untaken on a row keeping one: no text at RCV.NXT, the FIN-free run
      -- then `hold_fin` (`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`).
      obtain ⟨kept, hfT⟩ := hkf
      have hu6 : c6.recv.fin = false := by
        rcases hfin with h | h
        · rw [hfT] at h; cases h
        · rw [← hrecv6]; exact h.1
      have hoffS : sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val := by
        rcases hfin with h | ⟨-, h | h⟩
        · rw [hfT] at h; cases h
        · exact absurd kept h
        · rw [← hseg.seq_toNat, hseg.text]; exact h
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have hfinF : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfT
      have hoffS5 : sg.text.val = 0 ∨ c5.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤ c5.recv.next.val := by rw [h5recv]; exact hoffS
      have hruns5 : RunsInv lwE c5.early c5.recv.next.val c5.recv.edge.val := by
        rw [stageRuns, h5recv]; exact hruns
      have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
          (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
        rw [stageRing, h5recv]; exact hroom
      have hnot5 : ¬ inBoard (boardOf (lwE.view c5.early.rows) c5.early.len) c5.recv.next.val := by
        rw [stageRuns, h5recv]; exact hnot
      have htextLt : sg.text.val < 2 ^ 62 := Nat.lt_of_le_of_lt hseg.text_le (by omega)
      obtain ⟨c0, h0, post0, koff0, -, hne, ao, finU, -, hfinv, hhold⟩ :=
        TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off lwB lwE c5 c6 sg bytes
          (h5st.takesText hest) fresh5 hfinF hsyn' stageMask ring5 hruns5 hroom5
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hnot5 hbytes htextLt keptC5
          hoffS5 hc6 hu6
      obtain ⟨c0', h0', -, -, -, frame0, -, st0, -, rc0, -, -, rp0, us0⟩ :=
        TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_untaken_twin lwB lwE c5 c6 sg bytes
          (h5st.takesText hest) fresh5 hfinF hsyn' stageMask ring5 hruns5 hroom5
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hnot5 hbytes htextLt keptC5
          hoffS5 hc6 hu6
      obtain rfl := TcpLayerArrive.ok_inj (h0.symm.trans h0')
      have offNext5 : c5.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val ∨ TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤ c5.recv.next.val := by
        rcases hoffS5 with h | h
        · rw [h] at hne ⊢; omega
        · exact h
      have queueHistory : ∀ before r after,
          inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
        intro before r after historySplit
        have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
          rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
          apply TcpProtoSpec.SendStream.withPrefix_append_mem
          rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history kept
        have valid : RecvOk traceNet (cfgOf secret) inc.agreed before r :=
          (events _ seen).2.2.2.2.2.2
        exact valid.2.2.2.2.2.1
      obtain ⟨backingRun, backingMember, backingEnd⟩ :=
        hm.kept_fin_backed hft (isSome_of_keptFin hrfin kept)
      have backing5 : ∃ run ∈ boardOf (lwE.view c5.early.rows) c5.early.len,
          run.2 = c5.recv_cold.early_fin.val :=
        ⟨backingRun, by rw [stageRuns]; exact backingMember, by rw [stageFin]; exact backingEnd⟩
      -- The consumed count: the FIN-free run's, which `hold_fin` keeps.
      have hpost0 := post0
      dsimp only [ArriveTextOpenPost] at hpost0
      obtain ⟨heq0, -, hcons1, hcons2, hsig, -, -, -⟩ := hpost0
      have irs0 : c0.recv.irs = c5.recv.irs := by rw [heq0]
      have bufCount := hbuf5.1
      have bufCursor := hbuf5.2.1
      have bufSignal := hbuf5.2.2.1
      have consumed0 : c0.recv_cold.urgent_signaled = true →
          c0.recv_cold.consumed.val = c0.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        rw [irs0]
        cases hu : (((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) != 0#u8)
        · have hc := hcons2 hu
          rw [hsig, hu] at hs
          simp only [Bool.false_and, Bool.false_or] at hs
          rw [hc]
          exact bufSignal hs fresh5
        · rw [hcons1 hu]
          rw [fresh5] at bufCursor
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at bufCursor
          omega
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        have hcons6 : c6.recv_cold.consumed = c0.recv_cold.consumed := by rw [frame0]
        rw [hcons6, rc0]
        exact consumed0 (by rw [← us0]; exact hs)
      intro x
      have hq := TcpLayerTopDataGeneralGoTextFin.text_kept_fin_queue lwB lwE (c := c5) (c' := c6)
        (x := x) (h5st.takesText hest) fresh5 hseg hbytes hsyn hfT
        (by show rxVerd c arv.segment = .accept; exact hverd) rfl
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by show rxRcvWnd c = _; rw [h5recv]; rfl) rfl env.peer_syn queueHistory stageMask ring5
        hruns5 hroom5 (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact env.wnd_le) (by rw [h5recv]; exact hedge) hnot5 hrcv5 hearly5 keptC5
        backing5 hc6
      obtain ⟨sync, buffer, early⟩ := receive_kept_fin_hold lwB lwE (c := c5) (c0 := c0)
        (final := c6) (x := x) hseg hdata hsyn hfT
        (by show rxVerd c arv.segment = .accept; exact hverd) rfl
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by show rxRcvWnd c = _; rw [h5recv]; rfl) env.peer_syn (hsyncAll x) fresh5 keptC5
        (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact env.wnd_le)
        (by rw [h5recv]; exact hedge) queueHistory hrcv5 hbuf5 hearly5 hruns5 hnot5 backing5
        offNext5 hne rfl post0 koff0 ao finU hfinv hhold consumedAt
      exact ⟨hq, sync, buffer, early, fun h _ => absurd kept h,
        urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
          rp0⟩
    have hfinKf : TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false :=
      fun k => Bool.eq_false_iff.mpr (fun h => hkf ⟨k, h⟩)
    have hfinK0 : TcpLayerArrive.KeptFin c → (sg.flags &&& arrive.FIN) = 0#u8 := fun k =>
      and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfinKf k)
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, liftedStart, textStart,
      inOrder, hasText, cap⟩ | third | fourth
    · -- No retained FIN: the text stage takes the text in order and holds the rest.
      have noFinKept : keptPeerFin c = none := by
        exact (keptPeerFin_none_iff c).mpr (fun h => hnoKept (by
          unfold TcpLayerArrive.KeptFin
          exact ⟨h.2.1, h.2.2⟩))
      have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, stageFin]
        exact hnoKept
      by_cases hff : arv.segment.header.flags.fin = true
      · -- A FIN the run leaves untaken (RFC 9293 section 3.10.7.4, eighth check: at the receive
        -- edge, or not in order): the receive side is `text_fin_accept`'s, the urgent part the
        -- FIN-free run's (`arrive_text_untaken_twin`).
        have hu6 : c6.recv.fin = false := by
          rcases hfin with h | h
          · rw [hff] at h; cases h
          · rw [← hrecv6]; exact h.1
        obtain ⟨c0, -, post0, -, -, -, st0, -, rc0, -, -, rp0, us0⟩ :=
          arrive_text_untaken_twin lwB lwE (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
            stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
            (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
            (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hsyn0 hbytes
            (Nat.lt_of_le_of_lt hseg.text_le (by omega)) noKept (by rw [← hfl]; exact hff) hc6 hu6
        intro x
        obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
          TcpLayerTopDataGeneralGoTextFin.text_fin_accept lwB lwE (c := c5) (c' := c6) (x := x)
            (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hdata hsyn hff
            (by show rxVerd c arv.segment = .accept; exact hverd) rfl
            (by show rxRcvNxt c = _; rw [h5recv]; rfl)
            (by show rxRcvWnd c = _; rw [h5recv]; rfl) rfl env.peer_syn (hsyncAll x)
            stageMask
            (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
            (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
            (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
            (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5
            hearly5 noKept hc6
        exact ⟨hrq, hrcv6, hbuf6, hearly6, (fun _ h => by rw [hff] at h; cases h),
          urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
            rp0⟩
      have hff' : arv.segment.header.flags.fin = false := by simpa using hff
      have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
        and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hff')
      -- The text stage keeps no FIN either (a FIN the eviction forgets is no FIN kept).
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        obtain ⟨c6', hc6', -, noKept6⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
          bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
        rw [hc6] at hc6'
        obtain rfl := TcpLayerArrive.ok_inj hc6'
        rw [noFinKept, keptPeerFin_none_iff]
        exact fun h => noKept6.1 ⟨h.2.1, h.2.2⟩
      rw [kept6, noFinKept]
      intro x
      obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c5) (x := x)
          (sg := sg) (sl := sg)
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg rfl rfl
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
            (by rw [← hseg.flags]; exact hsyn))
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
            (by rw [← hseg.flags]; exact hff'))
          hbytes hdata hsyn (Or.inl hff')
          (by show rxVerd c arv.segment = .accept; exact hverd) rfl
          (by show rxRcvNxt c = _; rw [h5recv]; rfl)
          (by show rxRcvWnd c = _; rw [h5recv]; rfl) (List.append_nil _) env.peer_syn (hsyncAll x)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5 hearly5
          noKept hc6
      exact ⟨hrq, hrcv6, hbuf6, hearly6, fun _ _ => hpost,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost⟩
    · -- A retained FIN and in-order new text that stops before the FIN's run: the FIN stays
      -- pending and is queued with the held positions.
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
          c5 sg textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      have mask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
        (hc5a hA) hc5b
      obtain ⟨u, ustage, -, -, ufin, -, -, fin6, cold6, urgent6, reports6, -, -, backing, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (h5st.takesText hest) mask (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing]; exact hrunsMin)
          (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact liftedStart) textStart (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) (hfinK0 kept) hbytes hc6 (Or.inr stops)
      obtain ⟨held, heldIn, heldFin, -⟩ := stops
      obtain ⟨short, -, native, -, -⟩ := backing ⟨held, heldIn, heldFin⟩
      -- The take stops short of the FIN: the text stage keeps it where it was.
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        have edge6 : c6.recv.edge = c.recv.edge := by
          have h := congrArg (fun r : conn.Conn B E => r.recv.edge) frame6
          simpa [h5recv] using h
        have efin6 : c6.recv_cold.early_fin = c.recv_cold.early_fin := by rw [cold6, ufin, stageFin]
        have below : c6.recv.next.val ≤ c6.recv_cold.early_fin.val := by
          rw [efin6]; rw [stageFin] at short; omega
        have inside : c6.recv_cold.early_fin.val < c6.recv.edge.val := by
          rw [efin6, edge6]; exact kept.2
        rw [someFin, keptPeerFin, ite_eq_left ⟨fin6, below, inside⟩, efin6]
      rw [kept6, someFin]
      intro x
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [cold6] at signaled ⊢
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have textLiftedNat :
          textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
        obtain ⟨actual, lifting, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
        rw [liftedStart] at lifting
        obtain rfl := TcpLayerArrive.ok_inj lifting
        have start : position + 0#u64 = ok textPosition := by
          simpa only [hsyn0, bne_self_eq_false, TcpLayerTopDataGeneralPredictedSpec.from_false]
            using textStart
        rw [TcpLayerArrive.add_ok _ _ _ start, show (0#u64).val = 0 by rfl, Nat.add_zero]
        exact positionValue
      have nativeC : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE
          c c6 sg bytes textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes at native ⊢
        rw [h5recv, stageRing, stageRuns] at native
        exact native
      obtain ⟨queueOk, sync, buffer, early⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_queue lwB lwE (bts := bts) env hm
          (history kept) hest hsyncP hseg hdata hsyn (hfinKf kept) hverd hrfin kept hroom textLiftedNat
          hrunsMin fin6 (by rw [stageFin] at short; exact short) nativeC
          (by rw [cold6, ufin, stageFin]) consumedAt (ce && ecnOn c) samp
      exact ⟨queueOk, sync, buffer, early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 urgent6 cold6 reports6⟩
    · -- A retained FIN and a segment without text at RCV.NXT: the row stays as it is and the
      -- FIN is queued with the held positions.
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      obtain ⟨ustage, shape, efin, -⟩ := kept_fin_empty_text lwB h5recv (h5st.takesText hest)
        hle hedge hsyn0 (hfinK0 third.1) ring5 hrfin third hc6
      have n6 : c6.recv.next = c5.recv.next := by rw [shape]
      have e6 : c6.recv.edge = c5.recv.edge := by rw [shape]
      have f6 : c6.recv.fin = c5.recv.fin := by rw [shape]
      have ring6 : c6.recv_buffer = c5.recv_buffer := by rw [shape]
      have early6 : c6.early = c5.early := by rw [shape]
      have kept := third.1
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        unfold keptPeerFin
        rw [n6, e6, f6, efin, h5recv, stageFin]
      rw [kept6, someFin, early6]
      intro x
      have empty : arv.segment.data = [] := by
        have zero : sg.text.val = 0 := by
          have noText := third.2
          change ¬ 0 < sg.text.val at noText
          omega
        exact List.eq_nil_of_length_eq_zero (by rw [← hseg.text]; exact zero)
      obtain ⟨accepted, noPositions⟩ := TcpLayerTopDataGeneralGoTextOpen.empty_accept_taken
        (now := c.now.val) (bts := bts) (ceHonored := ce && ecnOn c)
        (queue := boardSeqs (boardOf (lwE.view c5.early.rows) c5.early.len) ++
          [UInt32.ofNat c.recv_cold.early_fin.val])
        (sample := samp) (a := inc.agreed) (p := inc.proto) hverd empty hsyn (hfinKf kept)
      obtain ⟨queueOk, sync, early, -, buffer⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.retained_fin_queue_without_new_positions env hm hest
          (history kept) hrfin kept hruns h5recv stageRing stageRuns stageFin accepted (hfinKf kept)
          noPositions rfl
          (fun y => by
            show y ∈ _ ++ [_] ↔ _
            rw [stageRuns, List.mem_append, List.mem_singleton])
      -- The urgent step moved RCV.UP and the urgent bookkeeping only: the queue, the
      -- held text and the ring read as on `c5`; the consumed count is the arm's.
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have congr6 := rx_sync_early_congr lwB lwE n6 e6 f6 irs6 efin ring6 early6 inc.agreed
        (inc.proto ++ [.received x])
      have buffer6 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length := by
        unfold RecvBufAt at buffer ⊢
        obtain ⟨b1, b2, -, b4⟩ := buffer
        refine ⟨by rw [ring6, stageRing]; exact b1, by rw [n6, f6, irs6, h5recv]; exact b2,
          fun signaled _ => consumedAt signaled, ?_⟩
        rw [ring6, stageRing]
        exact b4
      exact ⟨queueOk, congr6.1.mpr sync, buffer6, congr6.2.mpr early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 rfl rfl rfl⟩
    · -- A retained FIN and text off RCV.NXT: RCV.NXT stays, the text is held below the FIN or
      -- not at all, and the FIN stays with its run or is forgotten (`receive_off_next_kept_fin`).
      obtain ⟨kept, -, off⟩ := fourth
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      obtain ⟨c6', hc6', hpost, -, offPost, -⟩ :=
        TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE c5 sg bytes
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 (hfinK0 kept)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes
          (Or.inr (by rw [h5recv]; exact off))
      rw [hc6] at hc6'
      obtain rfl := TcpLayerArrive.ok_inj hc6'
      obtain ⟨n6, -, -, marker6, newBelow, -⟩ := offPost keptC5
      have hpost0 := hpost
      dsimp only [ArriveTextOpenPost] at hpost
      obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
      dsimp only [TakeTextBytesPost] at htake
      obtain ⟨-, -, -, -, -, -, hlen', hruns', -, -, -, -, -, -, -, -, -, -, hb1sub, hold, -,
        hb1bytes⟩ := htake
      have edge6 : c6.recv.edge = c5.recv.edge := by rw [heq]
      have fin6 : c6.recv.fin = c5.recv.fin := by rw [heq]
      have len6 : c6.recv_buffer.len = c5.recv_buffer.len := by
        apply UScalar.eq_of_val_eq
        rw [hlen', n6]
        simp
      have queueHistory : ∀ before r after,
          inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
        intro before r after historySplit
        have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
          rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
          apply TcpProtoSpec.SendStream.withPrefix_append_mem
          rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history kept
        have valid : RecvOk traceNet (cfgOf secret) inc.agreed before r :=
          (events _ seen).2.2.2.2.2.2
        exact valid.2.2.2.2.2.1
      obtain ⟨backingRun, backingMember, backingEnd⟩ :=
        hm.kept_fin_backed hft (isSome_of_keptFin hrfin kept)
      have bufCount := hbuf5.1
      have bufCursor := hbuf5.2.1
      have bufSignal := hbuf5.2.2.1
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        rw [irs6]
        cases hu : ((sg.flags &&& arrive.URG) != 0#u8)
        · have hc := hcons2 hu
          rw [hsig, hu] at hs
          simp only [Bool.false_and, Bool.false_or] at hs
          rw [hc]
          exact bufSignal hs fresh5
        · rw [hcons1 hu]
          rw [fresh5] at bufCursor
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at bufCursor
          omega
      intro x
      obtain ⟨queueOk, sync, buffer, early⟩ :=
        TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin lwB lwE (c := c5) (final := c6)
          (x := x) (sg := sg) hseg hdata hsyn (hfinKf kept)
          (by show rxVerd c arv.segment = .accept; exact hverd) rfl
          (by show rxRcvNxt c = _; rw [h5recv]; rfl)
          (by show rxRcvWnd c = _; rw [h5recv]; rfl) env.peer_syn (hsyncAll x) fresh5 keptC5
          (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact env.wnd_le)
          (by rw [h5recv]; exact hedge) queueHistory hrcv5 hbuf5 hearly5
          (by rw [stageRuns, h5recv]; exact hruns) (by rw [stageRuns, h5recv]; exact hnot)
          ⟨backingRun, by rw [stageRuns]; exact backingMember, by rw [stageFin]; exact backingEnd⟩
          (by rw [h5recv]; exact off) rfl n6 edge6 irs6 fin6 len6
          (by rw [← n6]; exact hruns') marker6 hb1sub newBelow hold hb1bytes consumedAt
      exact ⟨queueOk, sync, buffer, early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost0⟩
  intro x
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost, hurgent⟩ := core
  refine ⟨?_, hrcv6, hbuf6, hearly6, fun hkiss => hestAll hkiss x, hpost, hurgent, frame6, deferred6, geometry6, backed6, mark6⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, hlo, hhi⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [limit_eq'] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd
      arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack]
    rw [ackAction_open _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inl hin))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    (fun h0 _ => hce_back h0) (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_tail_accept

/-- `go_slice_recv_tail_accept` for both verdicts that reach the text stage
(`AcceptOrZeroWindow`): an acceptable segment as there, or one outside the window with the
zero-window allowance (RFC 9293 section 3.10.7.4, first check). Outside the window the run skips
`note_timestamp` and the CE mark (RFC 3168 section 6.1.5), the text stage takes nothing
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`), and the final row is the text
stage's row with an ACK owed and `owes` raised (`aogw_go_tail_shape`). A zero window holds no
retained FIN. -/
theorem go_slice_recv_tail (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : AcceptOrZeroWindow c arv.segment ce)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (TcpLayerTopDataGeneralGoTakesText.TextIss c →
          established inc.agreed (inc.proto ++ [.received x]) = true) ∧
        (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
          ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg ∧
        TextStageFrame lwB lwE c5 c6) ∧
      reply = .None ∧
      (rxInWin c arv.segment = true →
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) ∧
      (rxInWin c arv.segment = false →
        c' = { c6 with incarnation.ack_owed := true, owes := true }) := by
  rcases hverd with hacc | ⟨hverd, -, hzw⟩
  · have hin := rxInWin_of_accept hacc
    obtain ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, hcl, hncl⟩ :=
      go_slice_recv_tail_accept rb key net lwB lwE env hm hwf hruns hroom hle hedge hrecv hseg hdisc
        hce (fun h0 => hce_back h0 hacc) hrst hsyn hack hgo hrun hsui hest hkf1 hrfin hgeometry
        history hfin hacc hbytes hdata samp hsamp
    exact ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, fun _ => ⟨hcl, hncl⟩,
      fun (h0 : rxInWin c arv.segment = false) => absurd (hin.symm.trans h0) (by decide)⟩
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.outsideWindow`: no missing TSopt, no PAWS rejection, outside the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hout : rxInWin c arv.segment = false := rxInWin_of_outside hverd
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_false : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = false := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hout
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls _ hW _ hls => Or.inr ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hzw.1, hsyn, hzw.2⟩
  -- The run after the ACK check: no `note_timestamp`, no CE mark.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass
      hsyn' hack' hgo
  have hA : isAcc = false := hacc_false L W isAcc hL hW hacc
  have hc43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  subst hc43
  have hc5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
    hc5b (fun h => by rw [hA] at h; cases h)
  obtain ⟨hkeep, hseen, hwin, hset, -, -, -⟩ :=
    go_stage_rx_untaken lwB lwE env hest hgo hkf1 hc3 hc5
  have stageMask := go_stage_mask_untaken lwB lwE env hgo hc3 hc5
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- A zero window holds no retained FIN.
  have hzero : c.recv.edge.val = c.recv.next.val := by
    have h := hzw.1
    unfold rxRcvWnd at h
    omega
  have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
    change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    omega
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have htext : sg.text.val < 2 ^ 62 := Nat.lt_of_le_of_lt hseg.text_le (by omega)
  -- A FIN the allowance lets through stays untaken: the window is empty (`fin_zero_untaken`).
  have hfinZ : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      (c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62) := by
    by_cases hff : (Flags.ofNat sg.flags.val).fin = true
    · exact Or.inr ⟨TcpLayerTopDataGeneralGoTextFin.fin_zero_untaken lwB lwE (h5st.takesText hest)
        (by rw [h5recv]; exact hrfin) hff hsyn' hbytes htext (by rw [h5recv]; exact hzero)
        stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) noKept hc6,
        hnoKept, htext⟩
    · exact Or.inl (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by simpa using hff))
  obtain ⟨frame6, ge6, le6, edge6, -, -, -, -, -, -, -, -, deferred6, geometry6, backed6, -, mark6⟩ :=
    go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      stageMask hwf hruns hroom hle hedge hrfin hsyn0 (hfinZ.imp_right Or.inl) hbytes hgeometry hc6
  have noFinKept6 : keptPeerFin c6 = none :=
    (keptPeerFin_none_iff c6).mpr (fun h => by
      have := h.2.2; rw [edge6] at this; have := h.2.1; omega)
  have hcl6 : c6.state ≠ .Closed := by
    have hst6 : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by
      rw [frame6]; exact h5st
    rcases hst6.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  obtain ⟨hrep, hc'eq, -, -, hacked, -⟩ := htail hcl6
  obtain ⟨hao, hows⟩ := hacked hA
  have hc' : c' = { c6 with incarnation.ack_owed := true, owes := true } := by
    have h := hc'eq
    rw [hao, hows] at h
    exact h
  refine ⟨c5, c6, hc6, hkeep, ⟨hseen, hwin, hset⟩, ?_, hrep,
    fun (h0 : rxInWin c arv.segment = true) => absurd (h0.symm.trans hout) (by decide),
    fun _ => hc'⟩
  intro x
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hestL : TcpLayerTopDataGeneralGoTakesText.TextIss c →
      established inc.agreed (inc.proto ++ [.received x]) = true := by
    intro hkiss
    have hiu : c.send.iss.val < c.send.una.val := by
      have h1 := env.iss_le_una
      rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
      · exact h
      · by_cases he : c.state = .Established
        · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
          rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0
        · exact absurd (hkiss he) (by omega)
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hzero5 : c5.recv.edge.val = c5.recv.next.val := by rw [h5recv]; exact hzero
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpostF, hurg6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
      RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
      RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
      (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg := by
    by_cases hff : arv.segment.header.flags.fin = true
    · -- the FIN untaken: the FIN-free run's row up to the ACK bit (`text_fin_zero`)
      have hfF : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hff
      have hu6 : c6.recv.fin = false := by
        rcases hfinZ with h | h
        · rw [flag_false_of_and_zero (TcpLayerArrive.has_fin sg.flags) h] at hfF
          cases hfF
        · exact h.1
      obtain ⟨c0, -, post0, -, -, -, st0, -, rc0, -, -, rp0, us0⟩ :=
        arrive_text_untaken_twin lwB lwE (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
          stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hsyn0 hbytes htext
          noKept hfF hc6 hu6
      have hq6 : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++
          (keptPeerFin c6).toList := rfl
      have hnv : x.d.verdict ≠ .accept := by
        show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh
      have hrq := TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue lwB lwE (c := c5) (c' := c6)
        (x := x) (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hsyn hff hnv hq6
        hzero5 stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 noKept hc6
      obtain ⟨r1, r2, r3⟩ := TcpLayerTopDataGeneralGoTextFin.text_fin_zero lwB lwE (c := c5)
        (c' := c6) (x := x) (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hsyn hff
        hnv (by show rxRcvNxt c = _; rw [h5recv]; rfl) hq6 env.peer_syn hzero5 stageMask
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5 noKept hc6
      exact ⟨hrq, r1, r2, r3, (fun _ h => by rw [hff] at h; cases h),
        urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
          rp0⟩
    have hff' : (Flags.ofNat sg.flags.val).fin = false := by rw [← hfl]; simpa using hff
    have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
      and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff'
    obtain ⟨c6', hc6', hpost, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
      bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
      (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
      (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
    rw [hc6] at hc6'
    obtain rfl := TcpLayerArrive.ok_inj hc6'
    obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
      TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE (x := x) hpost
        (by rw [h5recv]; exact hrfin)
        (by show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh)
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by
          rw [show x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList from rfl, noFinKept6, Option.toList, List.append_nil]) env.peer_syn
        (by rw [stageRuns, h5recv]; exact hruns) hzero5 hrcv5 hbuf5
    exact ⟨hrq, hrcv6, hbuf6, hearly6, fun _ _ => hpost,
      TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost⟩
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestL, hpostF, hurg6, frame6, deferred6, geometry6, backed6, mark6⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, hlo, hhi⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [limit_eq'] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd
      arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack]
    rw [ackAction_open _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)
  have hzwx : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      (x.seg.header.seq = x.d.rcvNxt ∨
        (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) := by
    refine ⟨hzw.1, hsyn, ?_⟩
    rcases hzw.2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h0⟩
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inr hzwx))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    hce_back (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_tail

/-- The end of `go_slice_recv_tail`'s run for either verdict: the text stage's row with the ACK
owed and `owes` the tail set. -/
theorem tail_any_frame {c6 c' : conn.Conn B E} {b : Bool}
    (hin : b = true →
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }))
    (hout : b = false → c' = { c6 with incarnation.ack_owed := true, owes := true }) :
    c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
  cases hb : b
  · rw [hout hb]
  · by_cases hcl : c6.state = .Closed
    · rw [(hin hb).1 hcl]
    · obtain ⟨u, -, h⟩ := (hin hb).2 hcl
      rw [h]

/-- A row that keeps no FIN keeps none after the text stage of a segment without SYN and FIN:
`keptPeerFin` of the text stage's row is `none`. -/
theorem text_keeps_no_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hkeep : StageKeep c c5)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false) (hfin : arv.segment.header.flags.fin = false)
    (hrfin : c.recv.fin = false) (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    keptPeerFin c6 = none := by
  have ⟨h5recv, _, _, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) (by rw [← hfl]; exact hsyn)
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  obtain ⟨c6', hc6', -, noKept6⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
    bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
    (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
    (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  exact (keptPeerFin_none_iff c6).mpr (fun h => noKept6.1 ⟨h.2.1, h.2.2⟩)

/-- A row that keeps no FIN keeps none after the open run of a segment without SYN and FIN that
reaches the text stage (`AcceptOrZeroWindow`): `keptPeerFin` of the processed row is `none`. -/
theorem go_slice_keeps_no_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) :
    keptPeerFin c' = none := by
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hm', hpass, -⟩ := go_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b
  have none6 := text_keeps_no_fin lwB lwE hm hkeep hest hwf hruns hroom hle hedge hseg hsyn hfin0
    hrfin hbytes hnoKept hc6
  -- The tail after the text stage changes the ACK owed and `owes` only.
  have keptEq : keptPeerFin c' = keptPeerFin c6 := by
    by_cases hcl : c6.state = .Closed
    · cases hA : isAcc
      · rw [(htailZ hA).2.2 hcl]
      · rw [(htail hA).2.1 hcl]
    · cases hA : isAcc
      · rw [(htailZ hA).2.1 hcl]; rfl
      · obtain ⟨u, -, h⟩ := (htail hA).2.2 hcl
        rw [h]; rfl
  rw [keptEq, none6]

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN: a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds,
the CE mark taken when ECN is on and RTT sample `samp`; that decision meets
`RecvOk`, `c6` meets the receive-side clauses against the log with the
arrival appended, and the run ends in `c'` as `aogw_go_tail` reads it.
The case without a retained FIN of `go_slice_recv_tail`. -/
theorem go_slice_recv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, hcl, hncl⟩ :=
    go_slice_recv_tail_accept rb key net lwB lwE (Secret := Unit)
      (cfgOf := fun _ => tcpLocalConfigOf rb key) (secret := ()) (traceNet := net) (tolPpm := 0)
      env hm hwf hruns hroom hle hedge hrecv hseg hdisc hce hce_back hrst hsyn hack hgo hrun hsui
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin hverd hbytes hdata samp hsamp
  have noFinKept6 : keptPeerFin c6 = none :=
    text_keeps_no_fin lwB lwE hm hkeep (TcpLayerTopDataGeneralGoTakesText.TakesText.of_established hest)
      hwf hruns hroom hle hedge hseg hsyn hfin0 hrfin hbytes hnoKept hc6
  rw [noFinKept6] at hx
  simp only [Option.toList, List.append_nil] at hx
  refine ⟨c5, c6, hc6, hkeep, hwindow, ?_, hrep, hcl, hncl⟩
  intro x
  obtain ⟨r1, r2, r3, r4, r5, r6, -, -⟩ := hx
  exact ⟨r1, r2, r3, r4, r5 hkiss, r6 hnoKept hfin0⟩

/-- The zero-window ACK on the ESTABLISHED slice before the peer's FIN (RFC
9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments will
be acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"): the verdict is `.outsideWindow` and the allowance holds (`hzw`, what
`ActionOk` forces on that verdict). The run skips `note_timestamp` and the CE
mark (RFC 3168 section 6.1.5: "the TCP data receiver SHOULD ignore the CE
codepoint on out-of-window packets"), so the decision is processed with the CE
mark not taken; `arrive_text` takes nothing
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`), and the run ends in
the text stage's row with an ACK owed and `owes` raised
(`aogw_go_tail_shape`). The final row keeps the agreement the ACK check left and
its ECN state but for the CWR step (`tailEcn`). -/
theorem go_slice_recv_zero_window (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false)
    (hverd : rxVerd c arv.segment = .outsideWindow)
    (hzw : rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process false q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process false
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      c' = { c6 with incarnation.ack_owed := true, owes := true } ∧
      c'.agreed = c2.agreed ∧ c'.ecn = tailEcn c2 sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.outsideWindow`: no missing TSopt, no PAWS rejection, outside the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hout : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment
    · rfl
    · simp [rxVerd, hmiss, hrej, h0] at hverd
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_false : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = false := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hout
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls _ hW _ hls => Or.inr ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hzw.1, hsyn, hzw.2⟩
  -- The run after the ACK check: no `note_timestamp`, no CE mark.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass
      hsyn' hack' hgo
  have hA : isAcc = false := hacc_false L W isAcc hL hW hacc
  have hc43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  subst hc43
  have hc5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
    hc5b (fun h => by rw [hA] at h; cases h)
  obtain ⟨hkeep, hseen, hwin, hset, -, hagr5, hecn5⟩ :=
    go_stage_rx_untaken lwB lwE env (Or.inl hest) hgo
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 hc5
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The text stage takes nothing.
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin0)
  obtain ⟨c6', hc6', hpost, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg bytes
    (h5st.takesText (Or.inl hest)) (by rw [h5recv]; exact hrfin) hsyn0 hfin0 (by rw [stageRing]; exact hwf)
    (by rw [stageRuns, h5recv]; exact hruns) (by rw [stageRing, h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
    (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  have hcl6 : c6.state ≠ .Closed := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    have hst6 : c6.state = .Established := by rw [hpost'.1]; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
    rw [hst6]; intro hh; cases hh
  obtain ⟨hrep, hc'eq, -, -, hacked, -⟩ := htail hcl6
  obtain ⟨hao, hows⟩ := hacked hA
  have hc' : c' = { c6 with incarnation.ack_owed := true, owes := true } := by
    have h := hc'eq
    rw [hao, hows] at h
    exact h
  have hagr6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    rw [hpost'.1]; exact ⟨rfl, rfl⟩
  refine ⟨c5, c6, hc6, hkeep, ⟨hseen, hwin, hset⟩, ?_, hrep, hc',
    by rw [hc']; exact hagr6.1.trans hagr5, by rw [hc']; exact hagr6.2.trans hecn5⟩
  intro x
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
    · exact h
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed (inc.proto ++ [.received x]) = true := by
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hzero : c5.recv.edge.val = c5.recv.next.val := by
    have h := hzw.1
    unfold rxRcvWnd at h
    rw [h5recv]; omega
  obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
    TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE (x := x) hpost
      (by rw [h5recv]; exact hrfin)
      (by show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh)
      (by show rxRcvNxt c = _; rw [h5recv]; rfl) rfl env.peer_syn
      (by rw [stageRuns, h5recv]; exact hruns) hzero hrcv5 hbuf5
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestL, hpost⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, hlo, hhi⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [limit_eq'] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd
      arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack]
    rw [ackAction_open _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)
  have hzwx : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      (x.seg.header.seq = x.d.rcvNxt ∨
        (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) := by
    refine ⟨hzw.1, hsyn, ?_⟩
    rcases hzw.2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h0⟩
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inr hzwx))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack false
    (fun h0 => by cases h0) (fun _ h0 => by rw [hverd] at h0; cases h0)
    (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_zero_window

end Slice

end TcpLayerTopDataGeneralGo
