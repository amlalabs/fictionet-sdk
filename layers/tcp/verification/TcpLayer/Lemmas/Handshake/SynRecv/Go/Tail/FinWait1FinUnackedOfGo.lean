import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.AckKept
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive tail after an ACK check that opened the row** (RFC 9293
section 3.10.7.4, sixth to eighth checks). The old row `c` has its receive
bounds, ring, runs and room; its receive side is open, holds no FIN, and its
early runs do not start at RCV.NXT; it may hold the peer's FIN beyond RCV.NXT
(`KeptFin`). A segment without <RST> or <SYN>, with
<ACK>, with or without <FIN> (with <FIN> or a held FIN, `c2`'s cold mask is sound), that the receive test accepts or that the zero-window allowance
lets through (first check: "If the RCV.WND is zero, no segments will be
acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"), whose ACK check answered `Go` with a row `c2` in ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with `c`'s receiving side: no reply, and the run's
steps from `c2`: `heard` (`c3`), the Timestamps step (`c4`) and the CE step
(`c5`), both only for an acceptable segment (`rxInWin`), the `<CWR>` step,
the text stage (`c6`, with `ArriveTextOpenPost` for a segment without
<FIN> on a row without a held FIN), and the final row `c'`:
for an acceptable segment `c6` with `owes` raised by `tailOwes`; for one let
through by the allowance, `c6` owing an ACK, with `owes` raised. -/
theorem open_tail_shape_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv)
    (hcms2 : (s.header.flags.fin = true ∨ TcpLayerArrive.KeptFin c) → ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (s.header.flags.fin = false → ¬ TcpLayerArrive.KeptFin c →
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have hrunsMin := hruns
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hlim
    exact hlim
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c s = true := by
        cases h1 : rxInWin c s
        · simp [rxVerd, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg hlo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hIs : isAcc = rxInWin c s := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc
  -- The receive storage the ACK check keeps.
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sack_len hgo
  have finKept := TcpLayerArrive.arrive_ack_with_go_early_fin iR iM eR eM c c2 sg sack sack_len hgo
  -- The pre-text steps.
  obtain ⟨hc5s, hcold5, -, -, -, -, -, -, h5sound, -⟩ :=
    pre_text_shape_any (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (c2 := c2) (by rw [h2recv]; exact hlim) hc3 hc4a hc4b hc5a hc5b
  have h5st : c5.state = c2.state := by rw [hc5s]
  have h5recv : c5.recv = c.recv := by
    have e : c5.recv = c2.recv := by rw [hc5s]
    exact e.trans h2recv
  have h5buf : c5.recv_buffer = c.recv_buffer := by
    have e : c5.recv_buffer = c2.recv_buffer := by rw [hc5s]
    exact e.trans storage.1
  have h5early : c5.early = c.early := by
    have e : c5.early = c2.early := by rw [hc5s]
    exact e.trans storage.2
  have h5fin : c5.recv_cold.early_fin = c.recv_cold.early_fin := by
    have e : c5.recv_cold.early_fin = c2.recv_cold.early_fin := by rw [hcold5]
    exact e.trans finKept
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have keptIff : TcpLayerArrive.KeptFin c5 ↔ TcpLayerArrive.KeptFin c := by
    change (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val) ↔
      (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    rw [h5recv, h5fin]
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact h2st
  -- Without <FIN>: the text stage's post-condition.
  have postF : s.header.flags.fin = false → ¬ TcpLayerArrive.KeptFin c →
      ArriveTextOpenPost lwB lwE c5 c6 sg bytes := by
    intro hfin hnoKept
    have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
        (by rw [← hfl]; exact hfin)
    obtain ⟨actual, run, post⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
      hst5 (by rw [h5recv]; exact hrfin) hsyn0 hfin0
      (by rw [h5buf]; exact hwf) (by rw [h5early, h5recv]; exact hruns)
      (by rw [h5buf, h5recv]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [h5early, h5recv]; exact hnot) hbytes (fun h => hnoKept (keptIff.mp h))
    rw [hc6] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    exact post
  -- The text stage does not leave the row CLOSED or LISTEN: with <FIN> or a held FIN it is
  -- one `OpenTextStep` (`arrive_text_open_frame`); otherwise it keeps the state.
  have hopen6 : c6.state ≠ .Closed ∧ c6.state ≠ .Listen := by
    by_cases hc : s.header.flags.fin = true ∨ TcpLayerArrive.KeptFin c
    · have step := TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame iR iM eR eM lwB lwE hst5
        (h5sound (hcms2 hc)) (by rw [h5buf]; exact hwf)
        (by rw [h5early, h5recv, h5buf]; exact hrunsMin) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) hbytes hc6
      have live := TcpLayerTopCloseArriveFinTake.openTailState_live step.state hst5
      exact ⟨live.2.2.2, fun h => by
        rcases step.state with e | e
        · rw [h] at e; rcases hst5 with f | f | f <;> rw [f] at e <;> cases e
        · simp [h] at e⟩
    · have hF : s.header.flags.fin = false := by
        cases h : s.header.flags.fin
        · rfl
        · exact absurd (Or.inl h) hc
      have post := postF hF (fun h => hc (Or.inr h))
      have hst6 : c6.state = c5.state := by
        dsimp only [ArriveTextOpenPost] at post
        obtain ⟨shape, -⟩ := post
        rw [shape]
      rw [hst6, h5st]; rcases h2st with h | h | h <;> rw [h] <;> exact ⟨nofun, nofun⟩
  obtain ⟨hnc6, hnl6⟩ := hopen6
  obtain ⟨hreply, hshape, keeps, finOwes, -, unsentOwes⟩ := htail hnc6
  refine ⟨hreply, c3, c4, c5, c6, hc3, by rw [← hIs]; exact hc4a, by rw [← hIs]; exact hc4b,
    by rw [← hIs]; exact hc5a, by rw [← hIs]; exact hc5b, h5st, h5recv, h5buf, h5early, h5fin, hc6,
    postF, ?_⟩
  rcases Bool.eq_false_or_eq_true isAcc with hA | hA
  · -- Acceptable: the tail of `aogw_go_tail`, whose steps are the same calls.
    left
    obtain ⟨L', W', isAcc', c3', c4', c5', c6', hL', hW', hacc', hc3', hc4a', hc4b', hc5a', hc5b',
      hc6', htail'⟩ :=
      aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
        hack' hgo
    have hA' : isAcc' = true := by
      obtain ⟨W0, hW0, hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW'] at hW0
      obtain rfl := TcpLayerArrive.ok_inj hW0
      rw [acceptable_eq c hseg hlo hB2 hwnd L' W' isAcc' hL' hWv hacc', ← hIs]
      exact hA
    have e3 : c3' = c3 := TcpLayerArrive.ok_inj (hc3'.symm.trans hc3)
    rw [e3] at hc4a' hc4b'
    have e4 : c4' = c4 := by
      cases hS : c3.agreed.stamps
      all_goals first
        | exact TcpLayerArrive.ok_inj ((hc4a' hA' hS).symm.trans (hc4a hA hS))
        | rw [hc4b' (fun _ => hS), hc4b (fun _ => hS)]
    rw [e4] at hc5a' hc5b'
    have e5 : c5' = c5 := by
      by_cases hk : ce = true ∧ c4.agreed.ecn = .On
      · exact TcpLayerArrive.ok_inj ((hc5a' hA' hk.1 hk.2).symm.trans (hc5a hA hk.1 hk.2))
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hce => by
          cases hE : c4.agreed.ecn
          all_goals first | rfl | exact absurd ⟨hce, hE⟩ hk
        rw [hc5b' hoff, hc5b (fun _ => hoff)]
    rw [e5] at hc6'
    have e6 : c6' = c6 := TcpLayerArrive.ok_inj (hc6'.symm.trans hc6)
    rw [e6] at htail'
    obtain ⟨-, -, hfinal⟩ := htail' hA'
    obtain ⟨u, hu, hc'⟩ := hfinal hnc6
    exact ⟨hIs.symm.trans hA, u, hu, hc'⟩
  · -- Let through by the zero-window allowance: an ACK owed, `owes` raised.
    right
    refine ⟨hIs.symm.trans hA, answered_outside ackKept hseg hr' hsyn' hack' hpass
      (fun L W isAcc hL hW hacc => ?_) hlim hgo hrun hnc6 hnl6 (hIs.symm.trans hA) hshape keeps
      finOwes unsentOwes⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc

#print axioms open_tail_shape_any

/-- **`open_tail_shape_any` for a segment without <FIN>**: the text stage's
post-condition holds outright. -/
theorem open_tail_shape (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = false)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      ArriveTextOpenPost lwB lwE c5 c6 sg bytes ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
      hverd hrfin hbytes hgo hrun h2st h2recv
      (fun h => h.elim (fun h => by rw [hfin] at h; cases h) (fun h => absurd h hnoKept)) ackKept
  exact ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 hfin hnoKept, a13⟩

#print axioms open_tail_shape

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep) in
/-- **`open_tail_shape_any` for a segment with <FIN>**, its text stage split
over the same segment without its FIN (`TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`,
RFC 9293 section 3.10.7.4, seventh and eighth checks): `c0`, the row the
FIN-free segment leaves (`ArriveTextOpenPost`, no FIN kept), and the FIN step
from it: (A) the FIN taken in order below the receive edge (`arrive_fin` on a
row with RCV.NXT at the FIN, the held runs cleared); (B) the text whole at the
receive edge, so only an ACK is owed; (C) the FIN not in order, offered to
`hold_fin` (`FinHeldBoard`). The ACK check's row `c2` has a sound cold mask. -/
theorem open_tail_shape_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c0 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      ColdMaskSound c5 ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      arrive.Conn.arrive_text iR iM eR eM c5 (finFree sg) bytes = ok c0 ∧
      ArriveTextOpenPost lwB lwE c5 c0 (finFree sg) bytes ∧
      (¬ TcpLayerArrive.KeptFin c0 ∧ TcpLayerTopDataProcText.MarkerKept c5 c0) ∧
      ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c6 ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c5.recv.edge.val ∧
          x.recv.edge = c5.recv.edge ∧ x.recv.fin = false ∧ x.state = c5.state ∧
          c6.recv.fin = true ∧ c6.early.len = 0#usize ∧ TextFrame c5 x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c5 sg bytes
            (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c5 x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c5.recv.edge.val ∧ c6 = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c5.recv.edge.val) ∧
          (c5.recv.next.val ≤ TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val < c5.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c6
            (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val) c5.recv.edge.val)) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13⟩ :=
    open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
      hverd hrfin hbytes hgo hrun h2st h2recv (fun _ => hcms2) ackKept
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    pre_text_shape_any (iR := iR) (iM := iM) (eR := eR) (eM := eM) (c2 := c2)
      (isAcc := rxInWin c s) (by rw [h2recv]; exact hlim) a1 a2 a3 a4 a5
  have hcms5 : ColdMaskSound c5 := h5sound hcms2
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have keptIff : TcpLayerArrive.KeptFin c5 ↔ TcpLayerArrive.KeptFin c := by
    change (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val) ↔
      (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    rw [a7, a10]
  obtain ⟨c0, c6', h0run, hpost0, ⟨hnk0, mark0⟩, h6run, hcase⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c5 sg bytes
      (by rw [a6]; exact h2st) (by rw [a7]; exact hrfin) (by rw [← hfl]; exact hfin)
      (by rw [← hfl]; exact hsyn) hcms5 (by rw [a8]; exact hwf) (by rw [a9, a7]; exact hruns)
      (by rw [a7, a8]; exact hroom) (by rw [a7]; exact hle) (by rw [a7]; exact hedge)
      (by rw [a9, a7]; exact hnot) hbytes (by have := hseg.text_le; omega)
      (fun h => hnoKept (keptIff.mp h))
  obtain rfl := TcpLayerArrive.ok_inj (h6run.symm.trans a11)
  exact ⟨hreply, c3, c4, c5, c0, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hcms5, a11, h0run,
    hpost0, ⟨hnk0, mark0⟩, hcase, a13⟩

#print axioms open_tail_shape_fin

/-- **An ACK that leaves FIN-WAIT-1 has not acknowledged our FIN** (RFC 9293
section 3.10.7.4, fifth check, FIN-WAIT-1 STATE: "if the FIN segment is now
acknowledged, then enter FIN-WAIT-2 and continue processing in that state"):
when `arrive_ack_with` answers `Go` with a FIN-WAIT-1 row, SND.UNA is at or
below our FIN. The acknowledging run moves the row to FIN-WAIT-2
(`TcpLayerTopDataGeneralGoTakesText.ackedState`), so the FIN-WAIT-1-acked arm
of `OpenTailState` does not follow the ACK check. -/
theorem finWait1_fin_unacked_after_ack (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a p rs} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst2 : c2.state = .FinWait1) :
    ∀ at' : U64, c2.send.fin = .Sent at' → c2.send.una.val ≤ at'.val := by
  intro at' hfin
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin hrangeInside
  have h2una := inRangeFacts.una_after
  have hfa := inRangeFacts.fin_transition
  obtain ⟨hF, hT⟩ := hfa
  cases hcf : c.send.fin with
  | None =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, hfin2, -⟩ := hF rfl
    rw [hfin2] at hfin
    cases hfin
  | Queued =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, hfin2, -⟩ := hF rfl
    rw [hfin2] at hfin
    cases hfin
  | Sent at0 =>
    rw [hcf] at hF hT
    by_cases hac : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at0.val
    · obtain ⟨hfw, hcl, hla, hoth⟩ := hT (decide_eq_true hac)
      by_cases s1 : c.state = .FinWait1
      · rw [(hfw s1).2.1] at hst2; cases hst2
      by_cases s2 : c.state = .Closing
      · rw [(hcl s2).2.1] at hst2; cases hst2
      by_cases s3 : c.state = .LastAck
      · cases (hla s3).1
      · obtain ⟨-, hs, -⟩ := hoth s1 s2 s3
        rw [hs] at hst2
        exact absurd hst2 s1
    · obtain ⟨-, -, -, -, hfin2, -⟩ := hF (decide_eq_false hac)
      rw [hfin2] at hfin
      injection hfin with e
      subst e
      rw [h2una]
      by_cases hlt : c.send.una.val < ack.val
      · rw [ite_eq_left hlt] at hac; rw [ite_eq_left hlt]; omega
      · rw [ite_eq_right hlt] at hac; rw [ite_eq_right hlt]; omega

#print axioms finWait1_fin_unacked_after_ack

/-- The row after the ACK check stands in for the one the receive tail
starts from: a row with its state and send side has our FIN unacknowledged
in FIN-WAIT-1 (`finWait1_fin_unacked_after_ack`). -/
theorem finWait1_fin_unacked_of_go (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 : conn.Conn B E} {a p rs} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send) :
    c5.state = .FinWait1 → ∀ at' : U64, c5.send.fin = .Sent at' → c5.send.una.val ≤ at'.val := by
  intro s at' hf
  rw [hsend5] at hf ⊢
  exact finWait1_fin_unacked_after_ack lwB lwE env hgo (hst5.symm.trans s) at' hf

#print axioms finWait1_fin_unacked_of_go

open TcpLayerTopCloseArriveTextSpec (TailFrame) in
/-- **The receive tail changes only `TailFrame`'s fields**, for a segment with
or without <FIN>: `open_tail_shape_any` with its text stage read as
`TailFrame c5 c6`. Without FIN it is `ArriveTextOpenPost`'s first part; with
FIN it is that of the FIN-free row `c0` (`open_tail_shape_fin`) followed by
(A) `arrive_fin` (`arrive_fin_tailFrame`), (B) the ACK bit, or (C) what
`hold_fin` writes (the ACK bit, the kept FIN, the held runs, the cold mask).
The state moves as `OpenTailState` says; without FIN the state and the receive
FIN bit stay; with our FIN unsent, a taken peer FIN enters CLOSE-WAIT or
CLOSING and sets the receive FIN bit (`arrive_fin_unsent_state`). -/
theorem open_tail_frame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : s.header.flags.fin = true → ColdMaskSound c2)
    (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      TailFrame c5 c6 ∧ TcpLayerTopCloseArriveTextSpec.OpenTailState c5 c6 ∧
      c5.send = c2.send ∧
      (s.header.flags.fin = false → c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∧
      ((c5.state = .Established ∨ c5.state = .FinWait1) →
        (c6.send.fin = .None ∨ c6.send.fin = .Queued) →
        (c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∨
          (((c5.state = .Established ∧ c6.state = .CloseWait) ∨
            (c5.state = .FinWait1 ∧ c6.state = .Closing)) ∧ c6.recv.fin = true)) ∧
      (c5.ack_owed = true → c6.ack_owed = true) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  have nextLimit : c2.recv.next.val < seq.LIMIT.val := by rwa [h2recv]
  have sendKept {c3 c4 c5 : conn.Conn B E}
      (heard : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
      (stamped : rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
      (unstamped : (rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3)
      (marked : rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5)
      (unmarked : (rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) :
      c5.send = c2.send := by
    have shape := (pre_text_shape_any nextLimit heard stamped unstamped marked unmarked).1
    rw [shape]
  cases hf : s.header.flags.fin
  · obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
      open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
        hverd hrfin hbytes hgo hrun h2st h2recv (fun h => hcms2 (h.resolve_right hnoKept)) ackKept
    have post := a12 hf hnoKept
    have aown := TcpLayerTopCloseArriveFinTake.post_ack_owed iR iM eR eM lwB lwE post
    dsimp only [ArriveTextOpenPost] at post
    have hstate := congrArg (fun row : conn.Conn B E => row.state) post.1
    have hrecvFin := congrArg (fun row : conn.Conn B E => row.recv.fin) post.1
    exact ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
      TcpLayerTopCloseArriveFinTake.textFrame_tail post.1,
      Or.inl (TcpLayerTopCloseArriveFinTake.textFrame_state post.1).1, sendKept a1 a2 a3 a4 a5,
      fun _ => ⟨hstate, hrecvFin⟩, fun _ _ => Or.inl ⟨hstate, hrecvFin⟩, aown, a13⟩
  · obtain ⟨hreply, c3, c4, c5, c0, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a11, -, post0,
      -, hcase, a13⟩ :=
      open_tail_shape_fin lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
        hf hverd hrfin hnoKept hbytes hgo hrun h2st h2recv (hcms2 hf) ackKept
    have own0 := TcpLayerTopCloseArriveFinTake.post_ack_owed iR iM eR eM lwB lwE post0
    dsimp only [ArriveTextOpenPost] at post0
    have t0 : TailFrame c5 c0 := TcpLayerTopCloseArriveFinTake.textFrame_tail post0.1
    have s0 : c0.state = c5.state := (TcpLayerTopCloseArriveFinTake.textFrame_state post0.1).1
    have hstate := congrArg (fun row : conn.Conn B E => row.state) post0.1
    have hrecvFin := congrArg (fun row : conn.Conn B E => row.recv.fin) post0.1
    have key : TailFrame c5 c6 ∧ TcpLayerTopCloseArriveTextSpec.OpenTailState c5 c6 ∧
        (c5.ack_owed = true → c6.ack_owed = true) ∧
        ((c5.state = .Established ∨ c5.state = .FinWait1) →
          (c6.send.fin = .None ∨ c6.send.fin = .Queued) →
          (c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∨
            (((c5.state = .Established ∧ c6.state = .CloseWait) ∨
              (c5.state = .FinWait1 ∧ c6.state = .Closing)) ∧ c6.recv.fin = true)) := by
      rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, hfin, -, hxT, -⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, ao, hao, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩
      · have hxst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2 := by
          rw [hxs, a6]; exact h2st
        have hxl : x.recv.next.val < seq.LIMIT.val := by
          have e : c5.recv.edge.val = c.recv.edge.val := by rw [a7]
          omega
        refine ⟨TcpLayerTopCloseArriveTextSpec.tailFrame_trans
          (TcpLayerTopCloseArriveFinTake.textFrame_tail hxT)
          (TcpLayerTopCloseArriveTextSpec.arrive_fin_tailFrame iR iM eR eM hxst hxl hx),
          TcpLayerTopCloseArriveTextSpec.openTailState_of_same
            (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_state iR iM eR eM hxst hxl hx) hxs
            (TcpLayerTopCloseArriveFinTake.textFrame_state hxT).2,
          fun _ => TcpLayerArrive.arrive_fin_ack_owed iR iM eR eM _ _ hx, ?_⟩
        intro hst5 hunsent
        have hxstate := hst5
        rw [← hxs] at hxstate
        obtain ⟨-, est, wait⟩ := arrive_fin_unsent_state hxstate hfresh hxl hx hunsent
        refine Or.inr ⟨?_, hfin⟩
        rcases hst5 with h | h
        · exact Or.inl ⟨h, est (hxs.trans h)⟩
        · exact Or.inr ⟨h, wait (hxs.trans h)⟩
      · exact ⟨TcpLayerTopCloseArriveFinTake.tailFrame_ack t0 true, Or.inl s0, fun _ => rfl,
          fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
      · exact ⟨TcpLayerTopCloseArriveFinTake.tailFrame_ack t0 ao, Or.inl s0,
          fun h => hao (own0 h), fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
      · exact ⟨TcpLayerTopCloseArriveTextSpec.tailFrame_trans t0 rfl, Or.inl s0,
          fun h => hao (own0 h), fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
      · exact ⟨TcpLayerTopCloseArriveTextSpec.tailFrame_trans t0 rfl, Or.inl s0,
          fun h => hao (own0 h), fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
    exact ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, key.1, key.2.1,
      sendKept a1 a2 a3 a4 a5, (fun h => by cases h), key.2.2.2, key.2.2.1, a13⟩

#print axioms open_tail_frame

end Tail

section SynRecv

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

/-! ## The ACK check of a SYN-RECEIVED row -/

/-- On a SYN-RECEIVED row (`SlotWf`), an ACK with SND.UNA < SEG.ACK =< SND.NXT
(RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE): `accept_ack` on the row
`synAckedRow` makes (ESTABLISHED, or FIN-WAIT-1 after a CLOSE) keeps the
receiving side and leaves ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2. -/
theorem synRecv_ack_row {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (w mw wl1 ack : U64) (cm : U8)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (mask : ColdMaskSound (synAckedRow c w mw wl1 ack cm))
    {step : arrive.Step} {next : conn.Conn B E}
    (run : arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (synAckedRow c w mw wl1 ack cm) seg sack sackLen ack = ok (step, next)) :
    next.recv = c.recv ∧
      (next.state = .Established ∨ next.state = .FinWait1 ∨ next.state = .FinWait2) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  have sendRing := wf.send_ring
  have board := wf.sack_board
  have hConnected := wf.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened seg sack sackLen ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run'))
  rw [sameNext]
  have inRangeFacts := core
  have hrecv := inRangeFacts.recv_kept
  have afterAck := inRangeFacts.fin_transition
  dsimp only at afterAck
  refine ⟨hrecv, ?_⟩
  cases done : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) with
  | false =>
    rw [(afterAck.1 done).2.1]
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  | true =>
    rcases openedState with established | waiting
    · rw [((afterAck.2 done).2.2.2 (by rw [established]; nofun) (by rw [established]; nofun)
        (by rw [established]; nofun)).2.1]
      exact Or.inl established
    · exact Or.inr (Or.inr ((afterAck.2 done).1 waiting).2.1)

#print axioms synRecv_ack_row

end SynRecv
end TcpLayerTopHandshakeSynRecvGoTail
