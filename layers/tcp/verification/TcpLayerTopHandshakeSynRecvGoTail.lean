import TcpLayerTopCloseArriveClosingGoTailAny
import TcpLayerTopHandshakeSynRecvProcGo
import TcpLayerTopCloseArrivePeerFinGoRow
import TcpLayerTopCloseArriveFinTake

/-! # The receive tail of a SYN-RECEIVED arrival past the ACK check (`TcpLayerTopHandshakeSynRecvGoTail`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The native ACK check (`arrive_ack_with`, `ack_of_syn`) moves the row to
ESTABLISHED, or to FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4), and
runs `accept_ack` there; the rest of `arrive_open_general_with` (the sixth to
eighth checks) then runs on that row as on ESTABLISHED: the text is taken
(seventh check, ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 STATES: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers").

* `open_tail_shape_any`: the receive tail after an ACK check that answered `Go`
  with a row `c2` in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 whose receiving
  side is the old row's, for a segment without <RST> or <SYN>, with or
  without <FIN>, that is
  acceptable or let through by the zero-window allowance, on a receive side
  open and without a held FIN: the pre-text steps
  (`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape` reads them), the
  text stage, with its post-condition (`TcpLayerTopDataProcText.ArriveTextOpenPost`)
  for a segment without <FIN> (a FIN text stage leaves the row in a synced
  state, `TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`, so not CLOSED),
  and the final `owes` (and, for a segment the allowance let through, the ACK
  owed). It does not read the old row's state, so it serves
  SYN-RECEIVED, where `TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`
  (ESTABLISHED) does not apply.
* `open_tail_shape`: the same for a segment without <FIN>.
* `open_tail_shape_fin`: the same for a segment with <FIN>, its text stage
  split over the same segment without its FIN (`arrive_text_fin_board`): the
  FIN taken in order, the text whole at the receive edge, or the FIN offered
  to `hold_fin`.
* `arrive_fin_unsent_state`: the peer's FIN taken with our FIN unsent enters
  CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1, never TIME-WAIT.
* `synRecv_ack_row`: on a SYN-RECEIVED row, `accept_ack` on the row
  `synAckedRow` makes keeps the receiving side and leaves ESTABLISHED,
  FIN-WAIT-1 or FIN-WAIT-2: the two facts about `c2` that `open_tail_shape`
  takes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The receive test's verdicts that let a segment past the first check to
the ACK check (RFC 9293 section 3.10.7.4, first check): acceptable, or, at a
zero receive window, let through by the allowance for "valid ACKs, URGs, and
RSTs" (an <ACK> or <URG> at RCV.NXT, or an <ACK> at RCV.NXT + 1). -/
abbrev GoVerdict (c : conn.Conn B E) (s : Segment) : Prop :=
  rxVerd c s = .accept ∨
    (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
      ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
       (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true)))

/-- **The receive tail after an ACK check that opened the row** (RFC 9293
section 3.10.7.4, sixth to eighth checks). The old row `c` has its receive
bounds, ring, runs and room; its receive side is open, holds no FIN, and its
early runs do not start at RCV.NXT. A segment without <RST> or <SYN>, with
<ACK>, with or without <FIN> (with <FIN>, `c2`'s cold mask is sound), that the receive test accepts or that the zero-window allowance
lets through (first check: "If the RCV.WND is zero, no segments will be
acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"), whose ACK check answered `Go` with a row `c2` in ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with `c`'s receiving side: no reply, and the run's
steps from `c2`: `heard` (`c3`), the Timestamps step (`c4`) and the CE step
(`c5`), both only for an acceptable segment (`rxInWin`), the `<CWR>` step,
the text stage (`c6`, with `ArriveTextOpenPost` for a segment without
<FIN>), and the final row `c'`:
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
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : s.header.flags.fin = true → ColdMaskSound c2) :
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
      (s.header.flags.fin = false → ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true })) := by
  have hrunsMin := hruns
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at hlim
    exact hlim
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c s = true := by
        cases h1 : rxInWin c s
        · simp [rxVerd, hmiss, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg hlo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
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
  have postF : s.header.flags.fin = false → ArriveTextOpenPost lwB lwE c5 c6 sg bytes := by
    intro hfin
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
  -- The text stage does not leave the row CLOSED: without <FIN> it keeps the state; with
  -- <FIN> the row stays synced (`arrive_text_host`, RCV.NXT at most the edge).
  have hnc6 : c6.state ≠ .Closed := by
    cases hF : s.header.flags.fin with
    | false =>
      have post := postF hF
      have hst6 : c6.state = c5.state := by
        dsimp only [ArriveTextOpenPost] at post
        obtain ⟨shape, -⟩ := post
        rw [shape]
      rw [hst6, h5st]; rcases h2st with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    | true =>
      have hcms5 : ColdMaskSound c5 := h5sound (hcms2 hF)
      have hskip : ∀ pos : U64, seq.lift_seq c5.recv.next sg.seq = ok pos →
          c5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
        intro pos liftRun
        have hb : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
        obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c5.recv.next sg.seq hb)
        rw [liftRun] at liftedRun
        obtain rfl := TcpLayerArrive.ok_inj liftedRun
        have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
        unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
        split at value <;> omega
      obtain ⟨c6x, textRun, -, -, -, -, -, -, -, bounds, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec iR iM eR eM lwB lwE
          c5 sg bytes hst5 (by rw [h5recv]; exact hrfin) hcms5 (by rw [h5buf]; exact hwf)
          (by rw [h5early, h5recv, h5buf]; exact hrunsMin) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hlim) (by rw [h5recv]; exact hedge) hbytes hskip
          (fun h => hnoKept (keptIff.mp h)) (by have := hseg.text_le; omega)
      rw [hc6] at textRun
      obtain rfl := TcpLayerArrive.ok_inj textRun
      have goodIn : TcpLayerTopCloseArrivePeerFinGoRow.Synced c5.state = true := by
        rcases hst5 with h | h | h <;> simp [h, TcpLayerTopCloseArrivePeerFinGoRow.Synced]
      exact (TcpLayerTopCloseArrivePeerFinGoRow.synced_ne
        (TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host iR iM eR eM hc6 goodIn
          bounds.1).2.1).1
  obtain ⟨hreply, hshape, _, _, hown, -⟩ := htail hnc6
  refine ⟨hreply, c3, c4, c5, c6, hc3, by rw [← hIs]; exact hc4a, by rw [← hIs]; exact hc4b,
    by rw [← hIs]; exact hc5a, by rw [← hIs]; exact hc5b, h5st, h5recv, h5buf, h5early, h5fin, hc6,
    postF, ?_⟩
  rcases Bool.eq_false_or_eq_true isAcc with hA | hA
  · -- Acceptable: the tail of `aogw_go_tail`, whose steps are the same calls.
    left
    obtain ⟨L', W', isAcc', c3', c4', c5', c6', hL', hW', hacc', hc3', hc4a', hc4b', hc5a', hc5b',
      hc6', htail'⟩ :=
      aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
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
    obtain ⟨ho1, ho2⟩ := hown hA
    rw [ho1, ho2] at hshape
    exact ⟨hIs.symm.trans hA, hshape⟩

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
    (h2recv : c2.recv = c.recv) :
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
       (rxInWin c s = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true })) := by
  obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
      hverd hrfin hnoKept hbytes hgo hrun h2st h2recv (fun h => by rw [hfin] at h; cases h)
  exact ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 hfin, a13⟩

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
    (h2recv : c2.recv = c.recv) (hcms2 : ColdMaskSound c2) :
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
      ¬ TcpLayerArrive.KeptFin c0 ∧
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
       (rxInWin c s = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true })) := by
  obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13⟩ :=
    open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom hle hedge hnot hseg hrst hsyn hack
      hverd hrfin hnoKept hbytes hgo hrun h2st h2recv (fun _ => hcms2)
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
  obtain ⟨c0, c6', h0run, hpost0, hnk0, h6run, hcase⟩ :=
    TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c5 sg bytes
      (by rw [a6]; exact h2st) (by rw [a7]; exact hrfin) (by rw [← hfl]; exact hfin)
      (by rw [← hfl]; exact hsyn) hcms5 (by rw [a8]; exact hwf) (by rw [a9, a7]; exact hruns)
      (by rw [a7, a8]; exact hroom) (by rw [a7]; exact hle) (by rw [a7]; exact hedge)
      (by rw [a9, a7]; exact hnot) hbytes (by have := hseg.text_le; omega)
      (fun h => hnoKept (keptIff.mp h))
  obtain rfl := TcpLayerArrive.ok_inj (h6run.symm.trans a11)
  exact ⟨hreply, c3, c4, c5, c0, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hcms5, a11, h0run,
    hpost0, hnk0, hcase, a13⟩

#print axioms open_tail_shape_fin

open TcpLayerTopCloseArriveFinTake (TailFrame) in
/-- **The text stage of an open row keeps what the recovery record reads**:
`TailFrame` changes only receive-side fields, the state, the timers and the
deadlines, so the send side, the congestion and cold send state, the
retransmission, Karn and RTT state, the agreement, `last_send` and the ECN
timer hold are the row's (`TcpLayerTopRowRecovery.TailKeep`). -/
theorem tailKeep_of_tailFrame {c x : conn.Conn B E} (h : TailFrame c x) :
    TcpLayerTopRowRecovery.TailKeep c x := by
  unfold TailFrame at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]

#print axioms tailKeep_of_tailFrame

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
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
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
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2una, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfa⟩ :=
    hin hrange
  obtain ⟨hF, hT⟩ := hfa
  cases hcf : c.send.fin with
  | None =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, -, hfin2, -⟩ := hF rfl
    rw [hfin2] at hfin
    cases hfin
  | Queued =>
    rw [hcf] at hF
    obtain ⟨-, -, -, -, -, hfin2, -⟩ := hF rfl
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
    · obtain ⟨-, -, -, -, -, hfin2, -⟩ := hF (decide_eq_false hac)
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
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send) :
    c5.state = .FinWait1 → ∀ at' : U64, c5.send.fin = .Sent at' → c5.send.una.val ≤ at'.val := by
  intro s at' hf
  rw [hsend5] at hf ⊢
  exact finWait1_fin_unacked_after_ack lwB lwE env hgo (hst5.symm.trans s) at' hf

#print axioms finWait1_fin_unacked_of_go

open TcpLayerTopCloseArriveFinTake (OpenTailState) in
/-- The states `OpenTailState` leaves: the row's own, CLOSE-WAIT, CLOSING or
TIME-WAIT. -/
theorem openTail_new_state {c5 c6 : conn.Conn B E} (h : OpenTailState c5 c6) :
    c6.state = c5.state ∨ c6.state = .CloseWait ∨ c6.state = .Closing ∨
      c6.state = .TimeWait := by
  rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))
  · exact Or.inr (Or.inr (Or.inr e))

open TcpLayerTopCloseArriveFinTake (OpenTailState) in
/-- **TIME-WAIT after the receive tail comes from TIME-WAIT or FIN-WAIT-2**
(RFC 9293 section 3.10.7.4, eighth check): with our FIN unacknowledged on a
FIN-WAIT-1 row (`finWait1_fin_unacked_of_go`), the FIN-WAIT-1-acked arm of
`OpenTailState` does not occur. -/
theorem openTail_timeWait_of {c5 c6 : conn.Conn B E} (h : OpenTailState c5 c6)
    (fw1 : c5.state = .FinWait1 → ∀ at' : U64, c5.send.fin = .Sent at' →
      c5.send.una.val ≤ at'.val) :
    c6.state = .TimeWait → c6.state = c5.state ∨ c5.state = .FinWait2 := by
  intro tw
  rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h1, -, at', hf, hlt⟩ | ⟨h1, -⟩
  · exact Or.inl e
  · rw [e] at tw; cases tw
  · rw [e] at tw; cases tw
  · exact absurd (fw1 h1 at' hf) (by omega)
  · exact Or.inr h1

#print axioms openTail_timeWait_of

open TcpLayerTopCloseArriveFinTake (OpenTailState) in
/-- **The recovery record across the receive tail of an open row** past the
ACK check: `RowRecovery.of_tail` with its state premises read from
`OpenTailState`. A row the tail leaves in TIME-WAIT was in TIME-WAIT
(`DeferredOriginRowInv.non_live_no_handoff`) or FIN-WAIT-2
(`DeferredOriginRowInv.fin_acked_no_handoff`); the FIN-WAIT-1-acked arm does
not follow the ACK check (`finWait1_fin_unacked_of_go`). -/
theorem rowRecovery_of_open_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 c6 : conn.Conn B E} {a p rs}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send)
    (h : TcpLayerTopRowRecovery.RowRecovery c5 inc) (four : HasFourTuple c5.state)
    (open_ : OpenTailState c5 c6) (k : TcpLayerTopRowRecovery.TailKeep c5 c6)
    (timer : c6.timers.retransmit = c5.timers.retransmit ∨
      (c6.state = .TimeWait ∧ c6.timers.retransmit = seq.FAR)) :
    TcpLayerTopRowRecovery.RowRecovery c6 inc := by
  have d := h.deferred_origin four
  have tw := openTail_timeWait_of open_ (finWait1_fin_unacked_of_go lwB lwE env hgo hst5 hsend5)
  have ns := openTail_new_state open_
  refine h.of_tail (fun _ => four) (fun hs => ?_) (fun c l t => ?_) (fun nl => ?_) (fun fw => ?_)
    k timer
  · rcases ns with e | e | e | e
    · exact e.symm.trans hs
    all_goals (rw [e] at hs; cases hs)
  · refine ⟨fun e => by rw [e] at four; exact four, fun e => by rw [e] at four; exact four,
      fun e => ?_⟩
    rcases ns with e' | e' | e' | e'
    · exact t (e'.trans e)
    · rcases open_ with e'' | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact t (e''.trans e)
      all_goals (rw [e] at h1; cases h1)
    · rcases open_ with e'' | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact t (e''.trans e)
      all_goals (rw [e] at h1; cases h1)
    · exact t e'
  · rcases nl with e | e | e
    · rcases ns with e' | e' | e' | e'
      · exact d.non_live_no_handoff (Or.inl (e'.symm.trans e))
      all_goals (rw [e'] at e; cases e)
    · rcases ns with e' | e' | e' | e'
      · exact d.non_live_no_handoff (Or.inr (Or.inl (e'.symm.trans e)))
      all_goals (rw [e'] at e; cases e)
    · rcases tw e with e' | f2
      · exact d.non_live_no_handoff (Or.inr (Or.inr (e'.symm.trans e)))
      · exact d.fin_acked_no_handoff f2
  · rcases ns with e' | e' | e' | e'
    · exact d.fin_acked_no_handoff (e'.symm.trans fw)
    all_goals (rw [e'] at fw; cases fw)

#print axioms rowRecovery_of_open_tail

open TcpLayerTopCloseArriveFinTake (OpenTailState) in
/-- **`RowReads.tw_no_handoff` across the receive tail of an open row** past
the ACK check: a row the tail leaves in TIME-WAIT was in TIME-WAIT or
FIN-WAIT-2, and has no hand-off by its recovery record
(`DeferredOriginRowInv.non_live_no_handoff`,
`DeferredOriginRowInv.fin_acked_no_handoff`); the tail keeps the
retransmission state (`TailKeep.retrans`). -/
theorem twNoHandoff_of_open_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 c6 : conn.Conn B E} {a p rs}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send)
    (h : TcpLayerTopRowRecovery.RowRecovery c5 inc) (four : HasFourTuple c5.state)
    (open_ : OpenTailState c5 c6) (k : TcpLayerTopRowRecovery.TailKeep c5 c6) :
    c6.state = .TimeWait → c6.retrans.first_handoff = conn.FirstHandoff.None := by
  intro tw
  rw [k.retrans]
  rcases openTail_timeWait_of open_ (finWait1_fin_unacked_of_go lwB lwE env hgo hst5 hsend5) tw
    with e | f2
  · exact (h.deferred_origin four).non_live_no_handoff (Or.inr (Or.inr (e.symm.trans tw)))
  · exact (h.deferred_origin four).fin_acked_no_handoff f2

#print axioms twNoHandoff_of_open_tail

/-- **The peer's FIN with our FIN unsent** (RFC 9293 section 3.10.7.4, eighth
check): `arrive_fin` on a row in ESTABLISHED or FIN-WAIT-1 that has not taken
the peer's FIN, whose result has our FIN not sent (`None` or `Queued`), keeps
the send side and enters CLOSE-WAIT from ESTABLISHED ("Enter the CLOSE-WAIT
state") and CLOSING from FIN-WAIT-1 ("If our FIN has been ACKed ... enter
TIME-WAIT ...; otherwise, enter the CLOSING state"): our FIN is not sent, so
no ACK covers it and TIME-WAIT is not entered. -/
theorem arrive_fin_unsent_state {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6)
    (hfin0 : c6.send.fin = .None ∨ c6.send.fin = .Queued) :
    c6.send = x.send ∧ (x.state = .Established → c6.state = .CloseWait) ∧
      (x.state = .FinWait1 → c6.state = .Closing) := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -⟩ := first hfresh
  rcases hst with hE | hW
  · have hne : x.state ≠ .FinWait1 := by rw [hE]; intro h; cases h
    obtain ⟨off, on⟩ := est hE
    cases idle : x.idle
    · have e := off idle
      subst e
      exact ⟨rfl, fun _ => rfl, fun h => absurd h hne⟩
    · obtain ⟨_, _, e, -⟩ := on idle
      subst e
      exact ⟨rfl, fun _ => rfl, fun h => absurd h hne⟩
  · have hne : x.state ≠ .Established := by rw [hW]; intro h; cases h
    obtain ⟨unsent, sent⟩ := wait1 hW
    cases hxf : x.send.fin with
    | Sent at' =>
      exfalso
      obtain ⟨acked, pending⟩ := sent at' hxf
      by_cases done : x.send.una.val > at'.val
      · obtain ⟨_, e, -⟩ := acked done
        subst e
        have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
        rw [hxf] at h'
        rcases h' with h | h <;> cases h
      · obtain ⟨off, on⟩ := pending done
        cases idle : x.idle
        · have e := off idle
          subst e
          have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
          rw [hxf] at h'
          rcases h' with h | h <;> cases h
        · obtain ⟨_, _, e, -⟩ := on idle
          subst e
          have h' : x.send.fin = .None ∨ x.send.fin = .Queued := hfin0
          rw [hxf] at h'
          rcases h' with h | h <;> cases h
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl hxf)
      cases idle : x.idle
      · have e := off idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
      · obtain ⟨_, _, e, -⟩ := on idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr hxf)
      cases idle : x.idle
      · have e := off idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩
      · obtain ⟨_, _, e, -⟩ := on idle
        subst e
        exact ⟨rfl, fun h => absurd h hne, fun _ => rfl⟩

#print axioms arrive_fin_unsent_state

open TcpLayerTopCloseArriveFinTake (TailFrame) in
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
    (h2recv : c2.recv = c.recv) (hcms2 : s.header.flags.fin = true → ColdMaskSound c2) :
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
      TailFrame c5 c6 ∧ TcpLayerTopCloseArriveFinTake.OpenTailState c5 c6 ∧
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
       (rxInWin c s = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true })) := by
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
        hverd hrfin hnoKept hbytes hgo hrun h2st h2recv hcms2
    have post := a12 hf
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
        hf hverd hrfin hnoKept hbytes hgo hrun h2st h2recv (hcms2 hf)
    have own0 := TcpLayerTopCloseArriveFinTake.post_ack_owed iR iM eR eM lwB lwE post0
    dsimp only [ArriveTextOpenPost] at post0
    have t0 : TailFrame c5 c0 := TcpLayerTopCloseArriveFinTake.textFrame_tail post0.1
    have s0 : c0.state = c5.state := (TcpLayerTopCloseArriveFinTake.textFrame_state post0.1).1
    have hstate := congrArg (fun row : conn.Conn B E => row.state) post0.1
    have hrecvFin := congrArg (fun row : conn.Conn B E => row.recv.fin) post0.1
    have key : TailFrame c5 c6 ∧ TcpLayerTopCloseArriveFinTake.OpenTailState c5 c6 ∧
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
        refine ⟨TcpLayerTopCloseArriveFinTake.tailFrame_trans
          (TcpLayerTopCloseArriveFinTake.textFrame_tail hxT)
          (TcpLayerTopCloseArriveFinTake.arrive_fin_tailFrame iR iM eR eM hxst hxl hx),
          TcpLayerTopCloseArriveFinTake.openTailState_of_same
            (TcpLayerTopCloseArriveFinTake.arrive_fin_open_state iR iM eR eM hxst hxl hx) hxs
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
      · exact ⟨TcpLayerTopCloseArriveFinTake.tailFrame_trans t0 rfl, Or.inl s0,
          fun h => hao (own0 h), fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
      · exact ⟨TcpLayerTopCloseArriveFinTake.tailFrame_trans t0 rfl, Or.inl s0,
          fun h => hao (own0 h), fun _ _ => Or.inl ⟨hstate, hrecvFin⟩⟩
    exact ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, key.1, key.2.1,
      sendKept a1 a2 a3 a4 a5, (fun h => by cases h), key.2.2.2, key.2.2.1, a13⟩

#print axioms open_tail_frame

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep FinTailKeep) in
/-- **The FIN step of the receive tail, from ESTABLISHED or FIN-WAIT-1 with
our FIN not sent** (the three arms `open_tail_shape_fin` returns): what it
keeps (`TcpLayerTopCloseArriveFinTake.fin_tail_keep`), the receive ring's
size, and the state: kept with the receive FIN bit, or, on the peer's FIN
taken in order, CLOSE-WAIT from ESTABLISHED and CLOSING from FIN-WAIT-1 with
the receive FIN bit set (`arrive_fin_unsent_state`). -/
theorem fin_tail_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : (c.state = .Established ∨ c.state = .FinWait1) ∧
      (c.send.fin = .None ∨ c.send.fin = .Queued))
    (hpost0 : ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val) :
    FinTailKeep c c' ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    ((c'.state = c.state ∧ c'.recv.fin = c.recv.fin) ∨
      (((c.state = .Established ∧ c'.state = .CloseWait) ∨
        (c.state = .FinWait1 ∧ c'.state = .Closing)) ∧ c'.recv.fin = true)) := by
  have keep := TcpLayerTopCloseArriveFinTake.fin_tail_keep iR iM eR eM lwB lwE
    (hstate.1.elim Or.inl (fun h => Or.inr ⟨h, hstate.2⟩)) hpost0 hcase hedge
  have hp := hpost0
  dsimp only [ArriveTextOpenPost] at hp
  obtain ⟨heq0, -, -, -, -, -, -, take⟩ := hp
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, hlen0, -⟩ := take
  have hs0 : c0.state = c.state := by rw [heq0]
  have hf0 : c0.recv.fin = c.recv.fin := by rw [heq0]
  refine ⟨keep, ?_⟩
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, hfin, -, hxT, hbytes, -⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (TcpLayerTopCloseArriveFinTake.textFrame_state hxT).2
    have hxst : x.state = .Established ∨ x.state = .FinWait1 := by rw [hxs]; exact hstate.1
    have hxl : x.recv.next.val < seq.LIMIT.val := by omega
    have hrf := TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
      (hxst.elim Or.inl (fun h => Or.inr (Or.inl h))) hfresh hxl hx
    have hc'send : c'.send = c.send := by
      have fr := keep.frame
      unfold TcpLayerTopCloseArriveFinTake.TailFrame at fr
      rw [fr]
    obtain ⟨-, est, wait⟩ := arrive_fin_unsent_state hxst hfresh hxl hx
      (by rw [hc'send]; exact hstate.2)
    dsimp only [TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes] at hbytes
    obtain ⟨-, -, -, hlenx, -⟩ := hbytes
    refine ⟨by rw [hrf.1]; exact hlenx, Or.inr ⟨?_, hfin⟩⟩
    rcases hstate.1 with h | h
    · exact Or.inl ⟨h, est (hxs.trans h)⟩
    · exact Or.inr ⟨h, wait (hxs.trans h)⟩
  · exact ⟨hlen0, Or.inl ⟨hs0, hf0⟩⟩
  · obtain ⟨-, -, -, -, hs, -, hf, -, -⟩ := TcpLayerTopCloseArriveFinTake.finHeldBoard_frame iR iM eR eM lwE held
    refine ⟨?_, Or.inl ⟨hs.trans hs0, hf.trans hf0⟩⟩
    obtain ⟨ao, -, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ := held <;>
      exact hlen0

#print axioms fin_tail_row

open TcpLayerTopCloseArriveFinTake (finFree FinHeldBoard TextFrame FinTakeKeep) in
/-- **The delayed-ACK bookkeeping of the FIN step, from ESTABLISHED or
FIN-WAIT-1 with our FIN not sent** (the three arms `open_tail_shape_fin`
returns): at most one more segment not yet acknowledged, and the delayed-ACK
timer armed only over unacknowledged segments. The FIN-free row `c0` has both
(`arrive_text_unack_open`, `arrive_text_arm_open`); (A) the FIN taken on `c0`
up to its ACK bit, or on the text taken whole with the count raised by one
(`take_text_fin_split`), and `arrive_fin` keeps the count and the timer;
(B) and (C) keep `c0`'s receive side and timers. -/
theorem fin_tail_ack (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : (c.state = .Established ∨ c.state = .FinWait1) ∧
      (c.send.fin = .None ∨ c.send.fin = .Queued))
    (noKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun0 : arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0)
    (hpost0 : ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    c.recv.next.val ≤ c'.recv.next.val ∧
    c.recv.edge.val - c'.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    ((c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    ((c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      (c.ack_owed = true → c'.ack_owed = true) ∧
      (c'.ack_owed = true ∨
        ((c'.timers.ack = c.timers.ack ∨
            (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
              c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
          (c'.recv.next ≠ c.recv.next → c'.timers.ack ≠ c.timers.ack)))) := by
  have hp := hpost0
  dsimp only [ArriveTextOpenPost] at hp
  have heq0 := hp.1
  have take0 := hp.2.2.2.2.2.2.2
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take0
  obtain ⟨-, -, -, -, hn0, hle0, hlen0, -⟩ := take0
  have room0 : c.recv.edge.val - c0.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c0.recv_buffer.len.val := by omega
  have hs0 : c0.state = c.state := by rw [heq0]
  have hst3 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 :=
    hstate.1.elim Or.inl (fun h => Or.inr (Or.inl h))
  have h0open : c0.state ≠ .Closed := by
    rw [hs0]; rcases hst3 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hfF := TcpLayerTopCloseArriveFinTake.finFree_fin sg
  have u0 : c0.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 :=
    TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open iR iM eR eM hst3 noKept hfF hrun0
      h0open
  have a0 : (c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      c0.timers.ack ≠ seq.FAR → 0 < c0.recv.unacknowledged.val := fun hU =>
    (TcpLayerTopDataGeneralGo.arrive_text_arm_open iR iM eR eM hst3 noKept hfF hU hrun0
      h0open).2.2.2.2.1
  -- The ACK owed, or the delayed-ACK timer of the FIN-free row, for a row that is `c0`
  -- up to its ACK bit (raised only) and fields other than its timers and receive side.
  have held_arm : ∀ (y : conn.Conn B E) (ao : Bool), (c0.ack_owed = true → ao = true) →
      y.ack_owed = ao → y.timers = c0.timers → y.recv = c0.recv →
      (c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) →
      (c.ack_owed = true → y.ack_owed = true) ∧
        (y.ack_owed = true ∨
          ((y.timers.ack = c.timers.ack ∨
              (c.timers.ack = seq.FAR ∧ y.timers.ack ≠ seq.FAR ∧
                y.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
            (y.recv.next ≠ c.recv.next → y.timers.ack ≠ c.timers.ack))) := by
    intro y ao hao hya hyt hyr hU
    obtain ⟨-, -, t3, t4, -, t6⟩ :=
      TcpLayerTopDataGeneralGo.arrive_text_arm_open iR iM eR eM hst3 noKept hfF hU hrun0 h0open
    rw [hya, hyt, hyr]
    refine ⟨fun h => hao (t3 h), ?_⟩
    cases hb : ao
    · refine Or.inr ⟨t4, fun hn => ?_⟩
      rcases t6 hn with e | e
      · exact absurd (hao e) (by rw [hb]; exact Bool.false_ne_true)
      · exact e
    · exact Or.inl rfl
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, -, -, hxT, hxB, -, hshape⟩ | ⟨-, -, rfl⟩ |
    ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (TcpLayerTopCloseArriveFinTake.textFrame_state hxT).2
    have hxst : x.state = .Established ∨
        (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)) := by
      rw [hxs, hxsend]; exact hstate.1.elim Or.inl (fun h => Or.inr ⟨h, hstate.2⟩)
    have hxl : x.recv.next.val < seq.LIMIT.val := by omega
    have hu : c'.recv.unacknowledged = x.recv.unacknowledged :=
      TcpLayerTopCloseArriveFinTake.arrive_fin_open_unack iR iM eR eM hxst hfresh hxl hx
    have ha : c'.timers.ack = x.timers.ack :=
      (TcpLayerTopCloseArriveFinTake.arrive_fin_open_keep iR iM eR eM hxst hfresh hxl hx).2.1
    have hn : c'.recv.next.val = x.recv.next.val + 1 := by
      have e := (TcpLayerArrive.arrive_fin_next iR iM eR eM x c' hx).1
      have f : x.incarnation.recv.fin = false := hfresh
      simp only [f, Bool.false_eq_true, ↓reduceIte] at e
      exact e
    unfold TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes at hxB
    obtain ⟨hxn, -, -, -, -, hxlen, -⟩ := hxB
    have hbuf : c'.recv_buffer = x.recv_buffer :=
      (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
        (hxst.elim Or.inl (fun h => Or.inr (Or.inl h.1))) hfresh hxl hx).1
    have howed : c'.ack_owed = true := TcpLayerArrive.arrive_fin_ack_owed iR iM eR eM x c' hx
    have hextra := fun (_ : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val) =>
      (⟨fun _ => howed, Or.inl howed⟩ : (c.ack_owed = true → c'.ack_owed = true) ∧
        (c'.ack_owed = true ∨
          ((c'.timers.ack = c.timers.ack ∨
              (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
                c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
            (c'.recv.next ≠ c.recv.next → c'.timers.ack ≠ c.timers.ack))))
    refine ⟨by omega, by rw [hbuf]; omega, ?_, ?_, hextra⟩
    · rw [hu]
      rcases hshape with ⟨er, -⟩ | ⟨-, p1⟩
      · rw [er]; exact u0
      · exact p1
    · rw [hu, ha]
      rcases hshape with ⟨er, et⟩ | ⟨p0, -⟩
      · rw [er, et]; exact a0
      · exact fun _ _ => p0
  · exact ⟨hn0, room0, u0, a0, fun _ => ⟨fun _ => rfl, Or.inl rfl⟩⟩
  · obtain ⟨ao, hao, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ :=
      held <;> (refine ⟨hn0, room0, u0, a0, held_arm _ ao hao ?_ ?_ ?_⟩ <;> rfl)

#print axioms fin_tail_ack

end Tail

/-! ## The ACK check of a SYN-RECEIVED row -/

section SynRecv

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

/-- On a SYN-RECEIVED row (`SlotWf`), an ACK with SND.UNA < SEG.ACK =< SND.NXT
(RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE): `accept_ack` on the row
`synAckedRow` makes (ESTABLISHED, or FIN-WAIT-1 after a CLOSE) keeps the
receiving side and leaves ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2. -/
theorem synRecv_ack_row {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf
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
    apply span.trans_lt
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
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run'))
  rw [sameNext]
  have hrecv : next'.recv = opened.recv := core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := core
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

/-! ## Idle-timer helpers shared with the CLOSE-WAIT and CLOSING arms

Moved here from `TcpLayerTopCloseArrivePeerFinResidual` (same names) so that the
SYN-RECEIVED receive tail can use them. -/

namespace TcpLayerTopCloseArrivePeerFinResidual

open TcpLayerTopDataGeneralGo (IdleClauses)

/-- Helper: `IdleClauses` for a post-`arrive_fin` row in `CloseWait` or `Closing` when
`idle = .On` and `keep_alive_at`/`user_timeout_at`/`timers.idle` were recomputed via
`keepAliveVal`/`userTimeoutVal` after `heard` set `keep_alive_owed = .No`,
`keep_alive_from = c.now`, `last_heard = c.now`, `probes_unanswered = 0#u8`. -/
theorem idleClauses_of_rearm {B E : Type} (c' : conn.Conn B E)
    (hid : c'.idle = .On)
    (hfour : HasFourTuple c'.state)
    (hkam : c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutm : c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hkao : c'.keep_alive_owed = .No)
    (hpr0 : c'.probes_unanswered = 0#u8)
    (hkaf : c'.keep_alive_from = c'.now)
    (hos : c'.outstanding_since.val ≤ c'.now.val)
    (hiss : c'.send.iss.val ≤ c'.send.una.val)
    (hka_eq : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c')
    (hut_eq : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c')
    (hidl_eq : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val) :
    IdleClauses c' := by
  have hka_val : c'.keep_alive_at.val = keepAliveDeadline c' := by
    rw [hka_eq]; exact TcpLayerTopCloseArriveSpec.keepAliveVal_val_eq_keepAliveDeadline c'
  have hut_val : c'.user_timeout_at.val = userTimeoutDeadline c' := by
    rw [hut_eq]; exact TcpLayerTopCloseArriveSpec.userTimeoutVal_val_eq_userTimeoutDeadline c' hiss
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hut_valid : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val)) := by
    intro hne
    have hval_ne : userTimeoutDeadline c' ≠ seq.FAR.val := by
      rw [← hut_val]; exact fun e => hne (UScalar.eq_of_val_eq e)
    unfold userTimeoutDeadline at hval_ne
    by_cases hms : c'.user_timeout_ms = seq.FAR
    · simp [hms] at hval_ne
    · refine ⟨hms, hfour, ?_⟩
      by_cases hlt : c'.send.una.val < c'.send.max.val
      · exact Or.inl hlt
      · exfalso
        have hng : ¬ c'.send.max.val > c'.send.una.val := by omega
        have hpr2 : ¬ (2 ≤ c'.probes_unanswered.val) := by rw [hpr0]; decide
        cases hst : c'.state <;> cases hpa : c'.probe_answered <;>
          simp [hst, hpa, hms, hng, hpr2] at hval_ne
  refine ⟨hidl_eq, hka_val, hut_val, hut_valid, fun hne => ?_⟩
  have hka_or_ut : c'.keep_alive_at ≠ seq.FAR ∨ c'.user_timeout_at ≠ seq.FAR := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply UScalar.eq_of_val_eq
    rw [hidl_eq, hboth.1, hboth.2, Nat.min_self]
  have hlt_ka : c'.keep_alive_at ≠ seq.FAR →
      c'.keep_alive_ms ≠ seq.FAR ∧
      (c'.state = .Established ∨ c'.state = .CloseWait ∨ c'.state = .FinWait2) ∧
      c'.send.max = c'.send.una ∧
      c'.now.val < c'.keep_alive_at.val := by
    intro hka_ne
    have hv_ne : keepAliveDeadline c' ≠ seq.FAR.val := by
      rw [← hka_val]; exact fun e => hka_ne (UScalar.eq_of_val_eq e)
    unfold keepAliveDeadline at hv_ne
    by_cases hms : c'.keep_alive_ms = seq.FAR
    · simp [hms] at hv_ne
    · have hst_ok : c'.state = .Established ∨ c'.state = .CloseWait ∨ c'.state = .FinWait2 := by
        cases hst : c'.state <;> simp [hst, hkao] at hv_ne ⊢
      have hmx : c'.send.max = c'.send.una := by
        by_contra hne_mx
        rcases hst_ok with h0 | h0 | h0 <;> simp [h0, hkao, hms, hne_mx] at hv_ne
      have hms_lo : 1 ≤ c'.keep_alive_ms.val := by
        rcases hkam with h0 | h0
        · exact absurd h0 hms
        · exact h0.1
      have hnow_le : c'.now.val ≤ seq.FAR.val := by
        have := c'.now.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
      have hnow_lt : c'.now.val < seq.FAR.val := by
        by_contra hge
        have hnow_eq : c'.now.val = seq.FAR.val := by omega
        rcases hst_ok with h0 | h0 | h0 <;>
          simp [h0, hkao, hms, hmx, hkaf, hnow_eq, hpr0] at hv_ne
      refine ⟨hms, hst_ok, hmx, ?_⟩
      rw [hka_val]
      unfold keepAliveDeadline
      rcases hst_ok with h0 | h0 | h0 <;> (simp [h0, hkao, hms, hmx, hkaf, hpr0]; omega)
  have hlt_ut : c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧
      ¬ (c'.send.window = 0#u64 ∧ c'.probe_answered = conn.Answered.Yes ∧
          c'.send.una ≠ c'.send.iss) ∧
      c'.send.una.val < c'.send.max.val ∧
      c'.outstanding_since.val < c'.user_timeout_at.val := by
    intro hut_ne
    obtain ⟨hms, _, hor⟩ := hut_valid hut_ne
    have hlt_um : c'.send.una.val < c'.send.max.val := by
      rcases hor with h0 | ⟨_, h2⟩
      · exact h0
      · rw [hpr0] at h2; change 2 ≤ 0 at h2; omega
    have hv_ne : userTimeoutDeadline c' ≠ seq.FAR.val := by
      rw [← hut_val]; exact fun e => hut_ne (UScalar.eq_of_val_eq e)
    have hnot_zwp : ¬ (c'.send.window = 0#u64 ∧ c'.probe_answered = conn.Answered.Yes ∧
        c'.send.una ≠ c'.send.iss) := by
      rintro ⟨hw0, hpa, hne_iss⟩
      unfold userTimeoutDeadline at hv_ne
      have hsynF : (c'.send.una == c'.send.iss) = false := beq_false_of_ne hne_iss
      cases hst : c'.state <;> simp [hst, hpa, hsynF, hw0, hms] at hv_ne
    have hms_lo : 1 ≤ c'.user_timeout_ms.val := by
      rcases hutm with h0 | h0
      · exact absurd h0 hms
      · exact h0.1
    have hntw' : c'.state ≠ .TimeWait := by
      intro htw; unfold userTimeoutDeadline at hv_ne; simp [htw] at hv_ne
    have hut_eq' : c'.user_timeout_at.val = min (c'.outstanding_since.val + c'.user_timeout_ms.val) seq.FAR.val := by
      rw [hut_val]
      unfold userTimeoutDeadline
      have hgt : c'.send.una.val < c'.send.max.val := hlt_um
      cases hst : c'.state <;> cases hpa : c'.probe_answered <;>
        simp [hst, hms, hgt, HasFourTuple] at hfour hntw' hv_ne ⊢
      all_goals (
        try (by_cases hw0 : c'.send.window = 0#u64
             · by_cases hsi : c'.send.una = c'.send.iss
               · simp [hw0, hsi] at hv_ne ⊢
               · exfalso; exact hnot_zwp ⟨hw0, hpa, hsi⟩
             · simp [hw0] at hv_ne ⊢))
    have hos_le : c'.outstanding_since.val ≤ seq.FAR.val := by
      have := c'.outstanding_since.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
    have hos_lt : c'.outstanding_since.val < seq.FAR.val := by
      by_contra hge
      have heq : c'.outstanding_since.val = seq.FAR.val := by omega
      exact hut_ne (UScalar.eq_of_val_eq (by rw [hut_eq', heq]; omega))
    exact ⟨hms, hnot_zwp, hlt_um, by rw [hut_eq']; omega⟩
  refine ⟨⟨hid, ?_⟩, ?_⟩
  · rcases hka_or_ut with hka_ne | hut_ne
    · obtain ⟨hms, hst_ok, hmx, _⟩ := hlt_ka hka_ne
      exact Or.inl ⟨hka_ne, hms, hkao, hst_ok, hmx⟩
    · obtain ⟨hms, hnz, hlt_um, _⟩ := hlt_ut hut_ne
      exact Or.inr ⟨hut_ne, hms, hfour, hnz, Or.inl hlt_um⟩
  · by_cases hka_ne : c'.keep_alive_at ≠ seq.FAR
    · by_cases hut_ne : c'.user_timeout_at ≠ seq.FAR
      · obtain ⟨_, _, _, hka_gt⟩ := hlt_ka hka_ne
        obtain ⟨_, _, _, hut_gt⟩ := hlt_ut hut_ne
        exact ⟨c'.outstanding_since.val, hos, by rw [hidl_eq]; omega⟩
      · have hut_far : c'.user_timeout_at = seq.FAR := Classical.not_not.mp hut_ne
        obtain ⟨_, _, _, hka_gt⟩ := hlt_ka hka_ne
        have hka_le : c'.keep_alive_at.val ≤ seq.FAR.val := by
          have := c'.keep_alive_at.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
        exact ⟨c'.now.val, le_rfl, by rw [hidl_eq, hut_far]; omega⟩
    · have hka_far : c'.keep_alive_at = seq.FAR := Classical.not_not.mp hka_ne
      have hut_ne : c'.user_timeout_at ≠ seq.FAR := hka_or_ut.resolve_left hka_ne
      obtain ⟨_, _, _, hut_gt⟩ := hlt_ut hut_ne
      have hut_le : c'.user_timeout_at.val ≤ seq.FAR.val := by
        have := c'.user_timeout_at.hBounds; simp only [UScalarTy.U64_numBits_eq] at this; omega
      exact ⟨c'.outstanding_since.val, hos, by rw [hidl_eq, hka_far]; omega⟩


section Probes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem alive_heard_probes_unanswered {c c' : conn.Conn Bf Rn} {now : U64}
    (h : alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c now = ok c') :
    (c.idle = .On → c'.probes_unanswered = 0#u8) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  unfold alive.Conn.heard at h
  rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
  cases hi : c.incarnation.idle with
  | Off =>
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := TcpLayerArrive.ok_inj h
    exact ⟨(fun h0 => by change c.incarnation.idle = .On at h0; rw [hi] at h0; cases h0), fun _ => rfl⟩
  | On =>
    simp only [hi, ↓reduceIte] at h
    obtain ⟨_, _, _, harm, -⟩ := TcpLayerTopDataArriveAck.alive_arm_idle_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    rw [harm] at h
    obtain rfl := TcpLayerArrive.ok_inj h
    exact ⟨fun _ => rfl, (fun h0 => by change c.incarnation.idle = .Off at h0; rw [hi] at h0; cases h0)⟩

end Probes

end TcpLayerTopCloseArrivePeerFinResidual
