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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # The same-ACK slice with its open fields named (`TcpLayerTopDataGeneralGoSameAck`)

Two `RowMatchesInc` fields of the processed row of `Tcp.take_general` on an
ESTABLISHED row whose segment acknowledges SND.UNA, proved from the
translated code; `TcpLayerTopDataGeneralGoSameAckFields` uses them in the
host steps.

* `same_ack_retransmit`: on that slice the retransmission timer is the old
  row's, or the one `handle_ece` arms at now + RTO (RFC 3168 section 6.1.2),
  and a running timer is only extended. Read from
  `arrive_ack_with_sync_total_detail_spec` (the in-range ACK that
  acknowledges nothing new) and `go_slice_ack_view_with_retransmit` (the
  tail after the ACK check keeps the timer).
* `same_ack_retrans_timer_ge_lastSend`: `RowMatchesInc.retrans_timer_ge_lastSend`
  of the processed row. The arrival adds a `.received` entry, which
  `lastSend` skips, and SND.UNA and SND.MAX stay, so a timer the old row kept
  or extended still covers the last send. A timer that `handle_ece` arms
  from FAR is covered by the named premise `armed`, about the old row and
  old log only.
* `take_text_unack`, `arrive_text_unack`, `go_slice_unack`: the text stage
  counts at most one more segment not yet acknowledged (`text_taken` adds
  one, saturating), and the stages before it keep the count.
* `same_ack_ack_allowance_sync`: `RowMatchesInc.ack_allowance_sync` of the
  processed row. The log's ACK allowance after a processed arrival is one
  more than before, or one after an ACK was sent.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAck

open TcpLayerTopDataGeneralGoHost
open TcpLayerSackInv (RunsInv)

/-- The retransmission timer of the row `c'` a receive tail left after an ACK check that
keeps SND.UNA on an ESTABLISHED row, the tail keeping the send state and the timer of
the row `c2` the ACK check left (`tsend`, `ttimer`): the old row's timer or `now + RTO`
as `handle_ece` arms it, and a running timer is only extended. -/
theorem same_ack_retransmit_tail {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (send : c'.send = c2.send) (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (hsame : c'.send.una = c.send.una) :
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit =
        core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.timers.retransmit ≠ seq.FAR →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, lift, outside, inside, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have impossible := (outside (by omega)).1
    cases impossible
  have una := (inside range).una_after
  have notAdvancing : ¬ c.send.una.val < ack.val := by
    intro advancing
    have moved : c2.send.una = ack := by rw [una]; simp only [advancing, ↓reduceIte]
    have kept : c2.send.una = c.send.una := by rw [← send]; exact hsame
    rw [kept] at moved
    rw [moved] at advancing
    exact Nat.lt_irrefl _ advancing
  obtain ⟨_, _, _, timer, _⟩ :=
    (TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env hest hgo hkf1 lift range
      notAdvancing).1
  rw [sameTimer]
  exact timer

#print axioms same_ack_retransmit_tail

/-- On the same-ACK slice (an ESTABLISHED row, a segment with ACK and
without RST, SYN or FIN, accepted, on a row with no FIN received, whose
processed row keeps SND.UNA) the retransmission timer of the processed row
is the old row's or `now + RTO` as `handle_ece` arms it, and a running timer
is only extended. -/
theorem same_ack_retransmit {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hsame : c'.send.una = c.send.una) :
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit =
        core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.timers.retransmit ≠ seq.FAR →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val) := by
  obtain ⟨view, _, _, sameTimer, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, send, _⟩ := view
  exact same_ack_retransmit_tail lwB lwE env hgo hest hkf1 send sameTimer hsame

#print axioms same_ack_retransmit

/-- `RowMatchesInc.retrans_timer_ge_lastSend` of the row `c'` an arrival left
from `c`, for the record's new last log `inc'` with the arrival's
`.received` entry appended: `lastSend` skips that entry, SND.UNA and SND.MAX
stay, and the timer is kept, extended, or armed from FAR at `now + RTO`;
`armed` covers the last case. -/
theorem same_ack_retrans_timer_ge_lastSend {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hu : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (timer : (c'.timers.retransmit = c.timers.retransmit ∨
        c'.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
      (c.timers.retransmit ≠ seq.FAR →
        c.timers.retransmit.val ≤ c'.timers.retransmit.val))
    (armed : core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR →
      c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat))
    (hno : synRtoReinit tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) = false) :
    TcpLayerTopFrame.Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ running outstanding t0 r0 last
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial hno, hu] at last
  rw [hu, hmax] at outstanding
  by_cases far : c.timers.retransmit = seq.FAR
  · rcases timer.1 with kept | ece
    · exact absurd (kept.trans far) running
    · rw [ece] at running ⊢
      exact armed running far outstanding t0 r0 last
  · have old := hm.retrans_timer_ge_lastSend hft far outstanding t0 r0 last
    have later : ((c.timers.retransmit.val : Nat) : Rat) ≤ ((c'.timers.retransmit.val : Nat) : Rat) := by
      exact_mod_cast timer.2 far
    exact le_trans old later

#print axioms same_ack_retrans_timer_ge_lastSend

section Unack

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGo (AckKeep AckKeep.refl hold_early_ack write_uncovered_ack
  join_early_held_ack note_urgent_ack reset_closed_of_ne)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `take_text` counts at most one more segment not yet acknowledged
(`text_taken` adds one, saturating; its other steps keep the count) and keeps
the state. -/
theorem take_text_unack {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (noKept : ¬ TcpLayerArrive.KeptFin c)
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.state = c.state ∧ c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have kept := (hold_early_ack iR iM eR eM hc1).1
    rw [← (Prod.mk.inj (ok_inj h)).2]
    exact ⟨kept.state, by rw [kept.unacknowledged]; exact Nat.le_succ _⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨rfl, Nat.le_succ _⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : AckKeep c c1 := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨a, -⟩ := write_uncovered_ack iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨next, hnext, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : AckKeep c c3 := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨a.1, a.2, a.3, a.4, a.5⟩
            · have frame := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ c2 _ _ hc2
              have cold := TcpLayerArrive.write_uncovered_recv_cold iR iM eR eM _ c2 _ _ hc2
              have nextLower : c.recv.next.val ≤ next.val := by
                have sum := TcpLayerArrive.add_ok _ _ _ hnext
                change next.val = c2.recv.next.val + _ at sum
                have cursor : c2.recv.next = c.recv.next := frame.1
                rw [cursor] at sum
                omega
              have noJoin : ¬ (next.val ≤ c2.recv_cold.early_fin.val ∧
                  c2.recv_cold.early_fin.val < c2.recv.edge.val) := by
                rintro ⟨lower, upper⟩
                apply noKept
                change c2.recv_cold = c.recv_cold at cold
                have edge : c2.recv.edge = c.recv.edge := frame.2.2.2.1
                rw [cold] at lower
                rw [cold, edge] at upper
                exact ⟨nextLower.trans lower, upper⟩
              have joined := (join_early_held_ack iR iM eR eM hc3 (Or.inl noJoin)).1
              exact TcpLayerTopDataGeneralGo.AckKeep.trans a
                ⟨joined.1, joined.2, joined.3, joined.4, joined.5⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      obtain ⟨_, unack, _, _, hd, hun, -⟩ :=
        TcpLayerTopHandshakeSynRecvSpecs.text_taken_spec iR iM eR eM _
      rw [hd] at hc2
      obtain rfl := ok_inj hc2
      refine ⟨h1.state, ?_⟩
      show unack.val ≤ _
      rw [hun, ← h1.unacknowledged]
      have hmin := Nat.min_le_left (c1.recv.unacknowledged.val + 1) U8.max
      exact hmin

#print axioms take_text_unack

/-- `arrive_text` on a row in a state that takes text (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2: `arrive_text`'s state match) and a segment without
FIN that does not close the row counts at most one more segment not yet
acknowledged. -/
theorem arrive_text_unack_open {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (noKept : ¬ TcpLayerArrive.KeptFin c)
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state ≠ .Closed) :
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  have hne : c.state ≠ .SynReceived := by
    rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, tt⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ : s0 = c.incarnation.state ∧ tt = true := by
    rcases hst with e | e | e <;> change c.incarnation.state = _ at e <;> rw [e] at hsb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb) <;> exact ⟨e.symm, rfl⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : AckKeep c c1 := by
    split at hc1
    · exact (note_urgent_ack iR iM eR eM hc1).1
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have noStage : ¬ TcpLayerArrive.KeptFin c1 := by
    split at hc1
    · have fields := TcpLayerArrive.note_urgent_frame iR iM eR eM _ c1 _ _ hc1
      have marker := TcpLayerArrive.note_urgent_early_fin iR iM eR eM _ c1 _ _ hc1
      unfold TcpLayerArrive.KeptFin at *
      rw [fields.1, fields.2.1, marker]
      exact noKept
    · rw [← ok_inj hc1]
      exact noKept
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : c2.recv.unacknowledged.val ≤ c1.recv.unacknowledged.val + 1 ∧
      c2.state = c1.state := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        obtain ⟨t1, t2⟩ := take_text_unack iR iM eR eM noStage hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨t2, t1⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
    · split at hc2
      · obtain ⟨⟨b2, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨Nat.le_succ _, rfl⟩
  obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
  rw [TcpLayerArrive.has_fin, hfinF] at hbf
  obtain rfl := ok_inj hbf
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
  obtain rfl := ok_inj hc3
  split at h
  · exfalso
    exact hst' (reset_closed_of_ne iR iM eR eM (by rw [h2.2, h1.state]; exact hne) h)
  · rw [← ok_inj h]
    rw [← h1.unacknowledged]
    exact h2.1

#print axioms arrive_text_unack_open

/-- `arrive_text_unack_open` on an ESTABLISHED row that the run leaves
ESTABLISHED. -/
theorem arrive_text_unack {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (noKept : ¬ TcpLayerArrive.KeptFin c)
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state = c.state) :
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 :=
  arrive_text_unack_open iR iM eR eM hst noKept hfinF h (by rw [hst']; rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh)

#print axioms arrive_text_unack

end Unack

section SliceUnack

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)

/-- On the same-ACK slice the processed row counts at most one more segment not
yet acknowledged than the old row: the ACK check, `heard`, `note_timestamp`
and the ECN steps keep the receive side (`go_stage_rx`), and the text stage
adds at most one (`arrive_text_unack`). -/
theorem go_slice_unack {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hm', hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -, -, -, -, -, h52⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -, stageRing, stageRuns, stageFin, _⟩ :=
    hkeep
  by_cases kept : TcpLayerArrive.KeptFin c
  · -- a kept FIN: the text stage counts at most one segment and keeps the state (`go_text_stage`)
    have hmin : min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
    have hruns' := hruns
    rw [hmin] at hruns'
    obtain ⟨heq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, unack, -⟩ :=
      go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
        ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
        hwf hruns' hroom hle hedge hrfin
        (and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn')
        (fin0_any hseg hfin (go_tail_recv htail htailZ))
        hbytes hgeometry hc6
    have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
    obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
      have hcl6 : c6.state ≠ .Closed := by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
      cases hin : rxInWin c arv.segment
      · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
      · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
        exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
    show c6.recv.unacknowledged.val ≤ _
    rw [← h5recv]
    exact unack kept
  · have hst' : c'.state = c2.state :=
      (go_slice_arm lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hkf1
        hrfin (Or.inl kept) hfin hverd hbytes).1
    have hmin : min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
    have hruns' := hruns
    rw [hmin] at hruns'
    obtain ⟨heq, -⟩ :=
      go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
        ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
        hwf hruns' hroom hle hedge hrfin
        (and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn')
        (fin0_any hseg hfin (go_tail_recv htail htailZ)) hbytes hgeometry hc6
    have hcl : c6.state ≠ .Closed := by
      have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
      exact (h6st.takesText hest).ne_closed
    obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
      cases hin : rxInWin c arv.segment
      · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl)⟩
      · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl
        exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
    have h6st : c6.state = c5.state := hst'.trans h52.symm
    have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, stageFin]
      exact kept
    show c6.recv.unacknowledged.val ≤ _
    rw [← h5recv]
    by_cases hff : (Flags.ofNat sg.flags.val).fin = false
    · exact arrive_text_unack iR iM eR eM (h5st.takesText hest) noKept hff hc6 h6st
    · have hfinT : (Flags.ofNat sg.flags.val).fin = true := by simpa using hff
      have hu : c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c := by
        rcases hfin with h | h
        · exact absurd (by rw [← hfl]; exact h) hff
        · exact ⟨h.1, kept⟩
      have hnot : ¬ TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
        TcpLayerTopDataEarlyAbove.not_inBoard_of_runs
          (hm.early_above_next (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest))
      obtain ⟨c0, h0, -, -, -, -, st0, -, rc0, -⟩ := arrive_text_untaken_twin lwB lwE (h5st.takesText hest)
        (by rw [h5recv]; exact hrfin)
        ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns')
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot)
        (and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn') hbytes
        (Nat.lt_of_le_of_lt hseg.text_le (by omega)) noKept hfinT hc6 hu.1
      have h0st : c0.state = c5.state := st0.symm.trans h6st
      rw [rc0]
      exact arrive_text_unack iR iM eR eM (h5st.takesText hest) noKept
        (TcpLayerTopCloseArriveFinTake.finFree_fin sg) h0 h0st

#print axioms go_slice_unack

end SliceUnack

/-- `RowMatchesInc.ack_allowance_sync` of the row `c'` a processed arrival left
from `c`, for the record's new protocol log with the arrival's `.received`
appended: the log's ACK allowance grows by one (or restarts at one after an
ACK), so a row that counts at most one more unacknowledged segment stays
within it, and the allowance is positive. -/
theorem same_ack_ack_allowance_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent)
    (hproto : inc'.proto = inc.proto ++ [.received x]) (hagreed : inc'.agreed = inc.agreed)
    (hact : x.d.action = .process)
    (hunack : c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1) :
    TcpLayerTopFrame.Fld.ack_allowance_sync.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ _
  obtain ⟨old1, old2, -⟩ := hm.ack_allowance_sync hft hnss
  rw [hproto, hagreed, (TcpLayerTopDataProcBurstObs.ackAllowance_and_keepAlives_snoc_received
    inc.agreed inc.proto x hact).1]
  cases hz : (ackAllowance inc.agreed inc.proto).2
  · rw [hz] at old2
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩
  · have zero := old2 hz
    simp only [↓reduceIte]
    have zv : (0#u8).val = 0 := rfl
    rw [zero, zv] at hunack
    exact ⟨hunack, (fun h => by simp at h), (fun _ => Or.inl (by omega))⟩

#print axioms same_ack_ack_allowance_sync


end TcpLayerTopDataGeneralGoSameAck
