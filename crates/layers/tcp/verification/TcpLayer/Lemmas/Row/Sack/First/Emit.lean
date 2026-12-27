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
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Effect.Arrive.Constants

/-! # The pending-First rule across `Conn::sent`

A send after which the first resend is still owed (`sent_first_kept`) was an empty ACK sent
while the resend waited for the timestamp byte budget: it occupies no sequence space, so it
resends nothing and moves neither SND.NXT nor SND.MAX, and HighRxt, the recovery state and
SMSS are as they were. These are the facts `FirstOwed.after_sent` reads.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopRowSackFirstEmit

theorem sent_first_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (built : output.Built) (seg : Segment)
    (a : Agreed) (p : List Event)
    (hsent : output.Conn.sent iR iM eR eM row built now = ok row')
    (hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (hseq_le : built.plan.seq.val ≤ row.incarnation.send.max.val)
    (hcm : row'.congestion.mss = row.congestion.mss)
    (hdlen : seg.data.length = built.plan.text.val)
    (hsyn : seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = built.plan.flags.val.testBit 0) :
    row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      seg.isSyn = false ∧ ∀ y, retransmits a p seg y = false := by
  intro hf
  obtain ⟨hres, hrxt, hflags, htext⟩ :=
    TcpLayerTopTimersBurstSent.sent_first_kept iR iM eR eM now row row' built hsent hrto hf
  obtain ⟨endSeq, cur⟩ := TcpLayerTopTimersBurstSent.sent_cursor iR iM eR eM now row row' built hsent
  have hsf : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
    rw [hflags]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide
  have hend : endSeq = built.plan.seq := by
    by_contra hne
    rcases cur.end_ne.mp hne with h | h
    · rw [htext] at h; exact absurd h (by decide)
    · exact h hsf
  have hsyn0 : seg.header.flags.syn = false := by rw [hsyn, hflags]; rewrite [arrive.ACK_eq]; decide
  have hfin0 : seg.header.flags.fin = false := by rw [hfin, hflags]; rewrite [arrive.ACK_eq]; decide
  have hlen : seg.segLen = 0 := by
    unfold Segment.segLen
    rw [hdlen, htext, hsyn0, hfin0]; rfl
  refine ⟨hres, hrxt, cur.recovery, hcm, ?_, ?_, hsyn0,
    fun y => TcpLayerTopRowSackFirst.retransmits_of_segLen_zero y hlen⟩
  · apply UScalar.eq_of_val_eq
    rw [cur.next_val]; simp [hend]
  · apply UScalar.eq_of_val_eq
    rw [cur.max_val, hend]
    exact Nat.max_eq_right hseq_le

#print axioms sent_first_facts

end TcpLayerTopRowSackFirstEmit
