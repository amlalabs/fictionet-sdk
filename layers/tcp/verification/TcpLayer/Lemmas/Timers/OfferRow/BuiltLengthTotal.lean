import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.OfferRow.PlanOpenUnaLeOrQuiet
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Frame.Log

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

section Helpers

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem outgoing_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan) (win : U16)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ outg, output.Conn.outgoing bR bM eR eM row plan win = ok outg := by
  unfold output.Conn.outgoing
  simp only [lift, bind_ok]
  have hack : ∃ p, (if (plan.flags &&& arrive.ACK) != 0#u8 then do
      let ack1 ← seq.wire row.incarnation.recv.next; ok (row, ack1)
    else ok (row, 0#u32)) = ok p := by
    split
    · obtain ⟨w, hw⟩ := wire_total row.incarnation.recv.next
      rw [hw, bind_ok]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨⟨row1, ack⟩, hack⟩ := hack
  have hrow1 : row1 = row := by
    split at hack
    · obtain ⟨w, hw⟩ := wire_total row.incarnation.recv.next
      rw [hw, bind_ok] at hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
    · exact (Prod.mk.inj (ok_inj hack)).1.symm
  subst row1
  rw [hack, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  have hbody : ∀ (e e1 : conn.Ecn) (ecn_on ecn_enabled : Bool),
      ∃ outg,
        (do
          let (s, flags) ←
            if (plan.flags &&& arrive.SYN != 0#u8) = true then do
              let i3 ←
                if (decide (plan.flags &&& arrive.ACK = 0#u8) && ecn_enabled) = true then
                  ok (plan.flags ||| (arrive.ECE ||| arrive.CWR))
                else
                  if (plan.flags &&& arrive.ACK != 0#u8 && ecn_on) = true then ok (plan.flags ||| arrive.ECE)
                  else ok plan.flags
              ok (row.incarnation.send, i3)
            else
              if ecn_on = true then do
                let flags1 ←
                  if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true then
                    ok (plan.flags ||| arrive.ECE)
                  else ok plan.flags
                let i3 ←
                  if
                    (row.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64) &&
                      decide (core.num.U64.saturating_add plan.seq plan.text > row.incarnation.send.max) &&
                      decide (row.incarnation.send.window > 0#u64)) = true
                  then ok (flags1 ||| arrive.CWR)
                  else ok flags1
                ok (row.incarnation.send, i3)
              else ok (row.incarnation.send, plan.flags)
          let (flags1, urgent) ←
            if
              (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
                decide (plan.seq ≥ s.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
            then do
              let i2 ← row.incarnation.send_cold.urgent - plan.seq
              let i3 ← seq.min64 i2 65535#u64
              ok (flags ||| arrive.URG, UScalar.cast UScalarTy.U16 i3)
            else ok (flags, 0#u16)
          let i2 ← seq.wire plan.seq
          let s1 ←
            output.Conn.options bR bM eR eM
              { row with incarnation := { row.incarnation with
                  send := s,
                  agreed := { row.incarnation.agreed with ecn := e },
                  ecn := { row.incarnation.ecn with enabled := e1 } } }
              plan.flags (decide (plan.text > 0#u64))
          ok ({ source_port := row.incarnation.ends.local_port, destination_port := row.incarnation.ends.remote_port,
                sequence := i2, acknowledgment := ack, flags := flags1, window := win,
                urgent := urgent, options := s1 } : fictionet_proto_tcp.segment.Outgoing)) = ok outg := by
    intro e e1 ecn_on ecn_enabled
    have hflags : ∃ fl,
        (if (plan.flags &&& arrive.SYN != 0#u8) = true then do
          let i3 ←
            if (decide (plan.flags &&& arrive.ACK = 0#u8) && ecn_enabled) = true then
              ok (plan.flags ||| (arrive.ECE ||| arrive.CWR))
            else
              if (plan.flags &&& arrive.ACK != 0#u8 && ecn_on) = true then ok (plan.flags ||| arrive.ECE)
              else ok plan.flags
          ok (row.incarnation.send, i3)
        else
          if ecn_on = true then do
            let flags1 ←
              if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true then
                ok (plan.flags ||| arrive.ECE)
              else ok plan.flags
            let i3 ←
              if
                (row.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64) &&
                  decide (core.num.U64.saturating_add plan.seq plan.text > row.incarnation.send.max) &&
                  decide (row.incarnation.send.window > 0#u64)) = true
              then ok (flags1 ||| arrive.CWR)
              else ok flags1
            ok (row.incarnation.send, i3)
          else ok (row.incarnation.send, plan.flags)) = ok (row.incarnation.send, fl) := by
      split
      · split
        · simp only [bind_ok]; exact ⟨_, rfl⟩
        · split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
      · split
        · have hf1 : ∃ f1, (if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true
              then ok (plan.flags ||| arrive.ECE) else ok plan.flags) = ok f1 := by
            split <;> exact ⟨_, rfl⟩
          obtain ⟨f1, hf1⟩ := hf1
          rw [hf1, bind_ok]
          split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    obtain ⟨fl, hflags⟩ := hflags
    rw [hflags, bind_ok]; simp only [uncurry_apply_pair]
    have hurg : ∃ fu,
        (if
          (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
            decide (plan.seq ≥ row.incarnation.send.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
         then do
           let i2 ← row.incarnation.send_cold.urgent - plan.seq
           let i3 ← seq.min64 i2 65535#u64
           ok (fl ||| arrive.URG, UScalar.cast UScalarTy.U16 i3)
         else ok (fl, 0#u16)) = ok fu := by
      by_cases hu : (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
          decide (plan.seq ≥ row.incarnation.send.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
      · simp only [hu, ↓reduceIte]
        have hgt : plan.seq.val < row.incarnation.send_cold.urgent.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          exact hu.2
        obtain ⟨diff, hdiff, _⟩ := ok_of_spec
          (U64.sub_spec (x := row.incarnation.send_cold.urgent) (y := plan.seq) (Nat.le_of_lt hgt))
        obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists diff 65535#u64
        rw [hdiff, bind_ok, hmn, bind_ok]
        exact ⟨_, rfl⟩
      · simp only [hu, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨⟨flags1, urgent⟩, hurg⟩ := hurg
    rw [hurg, bind_ok]; simp only [uncurry_apply_pair]
    obtain ⟨wseq, hwseq⟩ := wire_total plan.seq
    rw [hwseq, bind_ok]
    obtain ⟨opts, hopts⟩ := options_total bR bM eR eM lwE
      { row with incarnation := { row.incarnation with
          agreed := { row.incarnation.agreed with ecn := e },
          ecn := { row.incarnation.ecn with enabled := e1 } } }
      plan.flags (decide (plan.text > 0#u64)) hEarly
    rw [hopts, bind_ok]
    exact ⟨_, rfl⟩
  cases row.incarnation.agreed.ecn <;> cases row.incarnation.ecn.enabled <;>
    simp only [bind_ok, uncurry_apply_pair, lift] <;> exact hbody _ _ _ _

private theorem full_header_len_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan) (win : U16) (text : Usize)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ oh, output.Conn.full_header_len bR bM eR eM row plan win text = ok oh := by
  unfold output.Conn.full_header_len
  obtain ⟨outg, houtg⟩ := outgoing_total bR bM eR eM lwE row plan win hEarly
  rw [houtg, bind_ok]
  obtain ⟨oh, hoh, _⟩ := ok_of_spec
    (TcpSegmentRfc.header_len_spec row.incarnation.ends.network outg 0#usize text)
  exact ⟨oh, hoh⟩

/-- `output.Conn.build` never errors on any well-formed live row and plan. -/
theorem build_total (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hRing : RingWf lwB row.recv_buffer)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    (hMss : (plan.flags &&& arrive.SYN) = 0#u8 → row.incarnation.agreed.send_mss.val ≤ 1460) :
    ∃ ob, output.Conn.build bR bM eR eM row plan = ok ob := by
  unfold output.Conn.build
  obtain ⟨win, hwin⟩ := window_field_total bR bM eR eM lwB row plan.flags hRing hShift hWnd hNxt hMss
  rw [hwin, bind_ok]
  simp only [lift, bind_ok]
  unfold output.Conn.needs_full_header
  simp only [lift, bind_ok]
  split
  · obtain ⟨oh, hoh⟩ := full_header_len_total bR bM eR eM lwE row plan win
      (UScalar.cast .Usize plan.text) hEarly
    rw [hoh, bind_ok]
    cases oh <;> exact ⟨_, rfl⟩
  · have hbody : ∀ (st : conn.Stamps) (hdr : Usize), hdr.val ≤ 65515 →
        ∃ ob,
          (do
            let cap ← 65515#usize - hdr
            if UScalar.cast UScalarTy.Usize plan.text <= cap then
              ok (some ({ plan := plan, header := hdr, window := win } : output.Built))
            else do
              let o ← output.Conn.full_header_len bR bM eR eM
                { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := st } } }
                plan win (UScalar.cast UScalarTy.Usize plan.text)
              match o with
              | none => ok (none : Option output.Built)
              | some h => ok (some ({ plan := plan, header := h, window := win } : output.Built))) = ok ob := by
      intro st hdr hhdr_le
      obtain ⟨cap, hcap, _⟩ := ok_of_spec (Usize.sub_spec (x := 65515#usize) (y := hdr) hhdr_le)
      rw [hcap, bind_ok]
      by_cases hfit : UScalar.cast .Usize plan.text <= cap
      · simp only [hfit, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hfit, ↓reduceIte]
        obtain ⟨oh, hoh⟩ := full_header_len_total bR bM eR eM lwE
          { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := st } } }
          plan win (UScalar.cast .Usize plan.text) hEarly
        rw [hoh, bind_ok]
        cases oh <;> exact ⟨_, rfl⟩
    cases row.incarnation.agreed.stamps <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · exact hbody .Off 20#usize (by decide)
    · exact hbody .On 32#usize (by decide)

/-- `output.Built.length` never overflows for any segment produced by `output.Conn.build`. -/
theorem built_length_total
    (row : conn.Conn B E) (plan : output.Plan) (built : output.Built)
    (hcm : TcpLayerTopTimersBurstHost.ColdTxSound row)
    (htx : TxChecksumAndMtuOk row)
    (hbuild : output.Conn.build bR bM eR eM row plan = ok (some built)) :
    ∃ len, output.Built.length built = ok len := by
  obtain ⟨_, hsum, hmax, _, _⟩ :=
    TcpLayerTopTimersBurstHost.build_header_and_len bR bM eR eM row plan built hcm htx hbuild
  unfold output.Built.length
  simp only [lift, bind_ok]
  have hle : built.header.val + (UScalar.cast .Usize built.plan.text).val ≤ Usize.max := by
    have h65535 : 65535 ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨len, hlen, _⟩ := ok_of_spec
    (Usize.add_spec (x := built.header) (y := UScalar.cast .Usize built.plan.text) hle)
  exact ⟨len, hlen⟩

/-- Every planned segment starts at or above `SND.UNA`, or uses no sequence space and starts at
SND.MAX or is the keep-alive one below SND.NXT with SND.MAX = SND.UNA (`QuietAt`). -/
theorem plan_segment_una_le_or_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (_hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    UnaLeHot row plan ∨ QuietAt row plan := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (.Segment plan) → o = some plan :=
    fun _ => segment_or_nothing_eq
  have hplan_syn : ∀ (r : conn.Conn B E) fl, fl.val.testBit 1 = true →
      r.incarnation.send.iss.val ≤ r.incarnation.send.una.val →
      r.incarnation.send.una.val ≤ r.incarnation.send.next.val →
      output.Conn.plan_syn bR bM eR eM r fl = ok (some plan) →
      UnaLeHot r plan ∨ QuietAt r plan :=
    fun r fl hb hi hu h => plan_syn_una_le_or_quiet bR bM eR eM r fl plan hb hi hu h
  have hplan_open : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan) →
      UnaLeHot row plan ∨ QuietAt row plan :=
    plan_open_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext
  unfold output.Conn.plan at hp
  cases hst : row.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact hplan_syn row _ (by simp only [arrive.SYN]; decide) hIssUna hUnaNext (hseg o hp ▸ ho)
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · simp only [lift, bind_ok] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      exact hplan_syn row _ (by simp only [arrive.SYN, arrive.ACK]; decide) hIssUna hUnaNext (hseg o hp ▸ ho)
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · simp only [lift, bind_ok] at hp
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          exact Or.inl ⟨hUnaNext, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK, arrive.FIN, arrive.SYN]; decide))⟩
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
          exact Or.inr (plan_ack_quietAt bR bM eR eM _ plan (hseg o hp ▸ ho))
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        exact Or.inr (plan_ack_quietAt bR bM eR eM _ plan (hseg o hp ▸ ho))
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))

/-- Every planned segment that occupies sequence space (data, SYN, or FIN) starts
at or above `SND.UNA`. Therefore `plan.seq < row.send.max` implies `SND.UNA < SND.MAX`. -/
theorem plan_segment_occupies_una_le (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true) :
    row.incarnation.send.una.val ≤ plan.seq.val := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with h | h
  · exact h.1
  · have hq := h.1
    rw [hocc] at hq; cases hq

/-- Every planned segment starts at or above SND.UNA, or is the keep-alive at SND.UNA - 1: one
octet below SND.NXT with SND.MAX = SND.UNA, no text, and the flags a bare `ACK`. -/
theorem plan_segment_seq_ge (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    (row.incarnation.send.una.val ≤ plan.seq.val ∧
      (row.incarnation.send.next.val ≤ plan.seq.val ∨ 0 < plan.text.val ∨
        (plan.flags &&& arrive.FIN) ≠ 0#u8)) ∨
      (plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        plan.text.val = 0 ∧ plan.flags = arrive.ACK) := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with
    h | ⟨hq, ⟨h, -⟩ | ⟨h1, h2⟩, hf⟩
  · exact Or.inl ⟨h.1, h.2.1⟩
  · left; rw [h]; exact ⟨by omega, Or.inl hNextMax⟩
  · right
    refine ⟨h1, h2, ?_, hf⟩
    rw [Bool.or_eq_false_iff] at hq
    have h0 := hq.1
    simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt] at h0
    have h0' : plan.text.val ≤ 0 := h0
    omega

/-- A planned segment with no text, SYN or FIN is an owed acknowledgment at SND.MAX
(`plan_ack`) or the keep-alive one octet below SND.NXT with SND.MAX = SND.UNA. -/
theorem plan_segment_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (htext : plan.text.val = 0)
    (hsf : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    (plan.seq = row.incarnation.send.max ∧ row.incarnation.ack_owed = true) ∨
      (plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una) := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with
    h | ⟨_, h, _⟩
  · exfalso
    rcases h.2.2 with h | h
    · omega
    · exact h hsf
  · exact h

/-- A prepared segment that uses no sequence space while data remains in flight is the owed ACK. -/
theorem prepared_owed_ack_of_empty_with_flight (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : TcpLayerTopTimersBurstHost.PreparedRowReady bR bM eR eM row built len)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (flight : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (text : built.plan.text = 0#u64)
    (noControl : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    built.plan.flags = arrive.ACK ∧ built.plan.seq = row.incarnation.send.max ∧
      row.incarnation.ack_owed = true := by
  rcases ready.planner_source with ⟨source, frame, -, run⟩ | ⟨_, flags, sequence, owed⟩
  · have send : source.incarnation.send = row.incarnation.send := by
      have same := congrArg (fun r : conn.Conn B E => r.incarnation.send) frame
      exact same
    have ackOwed : source.incarnation.ack_owed = row.incarnation.ack_owed := by
      have same := congrArg (fun r : conn.Conn B E => r.incarnation.ack_owed) frame
      exact same
    have issUnaSource : source.incarnation.send.iss.val ≤ source.incarnation.send.una.val := by
      rw [send]; exact ready.iss_una
    have unaNextSource : source.incarnation.send.una.val ≤ source.incarnation.send.next.val := by
      rw [send]; exact unaNext
    have nextMaxSource : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
      rw [send]; exact ready.next_max
    rcases plan_segment_una_le_or_quiet bR bM eR eM lwE source built.plan
      issUnaSource unaNextSource nextMaxSource run with occupied | ⟨_, ⟨sequence, owed⟩ | ⟨_, idle⟩, flags⟩
    · rcases occupied.2.2 with positive | control
      · rw [text] at positive; exact (Nat.lt_irrefl 0 positive).elim
      · exact (control noControl).elim
    · exact ⟨flags, sequence.trans (congrArg conn.Sending.max send), ackOwed ▸ owed⟩
    · rw [send] at idle
      exact (Nat.ne_of_lt flight (congrArg UScalar.val idle.symm)).elim
  · exact ⟨flags, sequence, owed⟩

end Helpers

theorem fin_not_sent_of_pre_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss) :
    ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
  intro at' hfin
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hof := (hm.fin_sent_iff four).1 at' hfin
  have hph := hm.phase_eq
  rcases hState with hs | hs
  · simp only [rowPhase, hs, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph
    have hpsNone : (peerSyn inc.proto).isSome = false := by
      unfold phase at hph
      cases hps : (peerSyn inc.proto).isSome
      · rfl
      · exfalso
        cases hest : established inc.agreed inc.proto <;> simp [hps, hest, hof] at hph
    have hNoSyns : ourSyns inc.proto = [] :=
      (hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1
    unfold ourFinSeq at hof
    obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
    have htxMem : tx ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
    have htxPred := List.find?_some hfind
    have hRstF : tx.seg.header.flags.rst = false := by
      cases hr : tx.seg.header.flags.rst <;> simp_all
    have hSynF : tx.seg.header.flags.syn = false := by
      cases hsy : tx.seg.header.flags.syn with
      | false => rfl
      | true =>
        exfalso
        have hmem : tx.seg ∈ ourSyns inc.proto := by
          unfold ourSyns
          rw [List.mem_filter]
          exact ⟨List.mem_map.mpr ⟨tx, htxMem, rfl⟩, hsy⟩
        rw [hNoSyns] at hmem; cases hmem
    have hEvMem : Event.sent tx ∈ inc.proto := by
      unfold txs at htxMem
      obtain ⟨ev, hev, hEq⟩ := List.mem_filterMap.mp htxMem
      cases ev with
      | sent t => cases hEq; exact hev
      | _ => cases hEq
    obtain ⟨p, q, hSplit⟩ := List.append_of_mem hEvMem
    have hPreMem : (p, Event.sent tx) ∈ withPrefix inc.proto := by
      rw [hSplit]; unfold withPrefix
      simpa using mem_withPrefixAux_split p q (.sent tx) []
    have hSendOk := (hEvOk (p, .sent tx) hPreMem).2.2.2.2.2.2
    have hSynced : synced inc.agreed p = true :=
      (hSendOk.2.1.2.2.2.2.2.2.1 hSynF hRstF).1
    have hpsP : (peerSyn p).isSome = true := by
      unfold synced phase established at hSynced
      cases hp : (peerSyn p).isSome
      · cases he : (ourSyns p).isEmpty <;> simp [hp, he] at hSynced
      · rfl
    obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hpsP
    unfold peerSyn at hrx
    have hrxMem : rx ∈ rxs p := List.mem_of_find?_eq_some hrx
    have hrxPred := List.find?_some hrx
    have hrxMemAll : rx ∈ rxs inc.proto := by
      rw [hSplit]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hrxMem
    have hpsSome : (peerSyn inc.proto).isSome = true := by
      unfold peerSyn; rw [Option.isSome_iff_ne_none]; intro hnone
      exact absurd hrxPred (by simpa using List.find?_eq_none.mp hnone rx hrxMemAll)
    rw [hpsNone] at hpsSome; cases hpsSome
  · simp only [rowPhase, hs] at hph
    unfold phase at hph
    cases hps : (peerSyn inc.proto).isSome <;> cases hest : established inc.agreed inc.proto <;>
      simp [hps, hest, hof] at hph
    split at hph <;> cases hph

/-- The incarnation a row matches is its record's last: every earlier one has
ended (`Linked`, `ended_of_dropLast`), and a matched one has not (`not_ended`). -/
theorem last_of_matched {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hmem : inc ∈ cs nm) :
    (cs nm).getLast? = some inc := by
  have hlinked := (reads.1 nm hm.in_names).2.1
  have hend := TcpLayerTopTimersTickFrameLog.ended_of_dropLast none (cs nm) hlinked
  have hne : cs nm ≠ [] := List.ne_nil_of_mem hmem
  rw [← List.dropLast_append_getLast hne] at hmem
  rcases List.mem_append.1 hmem with h | h
  · have h1 := hend inc h
    rw [hm.not_ended] at h1
    cases h1
  · rw [List.mem_singleton] at h
    rw [h]
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    simp

#print axioms build_total
#print axioms built_length_total
#print axioms plan_segment_occupies_una_le
end TcpLayerTopTimersOfferRow
