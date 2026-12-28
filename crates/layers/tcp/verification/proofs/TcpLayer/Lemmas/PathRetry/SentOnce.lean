import TcpLayer.Lemmas.PathRetry.SentTable
import TcpLayer.Lemmas.Stream.GoBack.Lift
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Inv.PathRetry.Once

/-! # The segment behind each packet, across a sent segment

`FlightSentOnce.after_sent`: a packet whose send time the table keeps is clear of the segment just
sent, so its own segment still went once; new text went in that segment alone. A FIN that goes
again after such a packet sets `fin_resent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (HasPacket)
open TcpLayerTopStreamGoBack (lift_of_inRange32)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E} {agreed : Agreed}
  {tr : List (Entry Message)}

/-- An octet of the segment behind a packet is one of the packet, or the FIN right after it. -/
theorem PacketSentOnce.octet {time first last i : Nat} {s : Tx}
    (sent : PacketSentOnce before agreed tr time first last i s) (ordered : first < last)
    (short : last ≤ first + 1073741826) {y : UInt32} (carried : occupies s.seg y = true) :
    ∃ pos, UInt32.ofNat pos = y ∧ first ≤ pos ∧
      (pos < last ∨ (pos = last ∧ FinAfter before last)) := by
  unfold occupies at carried
  rw [sent.seq] at carried
  obtain ⟨pos, low, high, same⟩ := lift_of_inRange32 carried
    (by rcases sent.len with len | ⟨len, _⟩ <;> omega)
  refine ⟨pos, same, low, ?_⟩
  rcases sent.len with len | ⟨len, fin⟩
  · exact .inl (by omega)
  · exact (Nat.lt_or_eq_of_le (show pos ≤ last by omega)).imp_right (⟨·, fin⟩)

/-- A position near the window that the log has outstanding lies in `[SND.UNA, SND.MAX)`. -/
theorem window_of_outstanding {st : SndState} {una max pos : Nat}
    (start : st.una = UInt32.ofNat una) (finish : st.nxt = UInt32.ofNat max)
    (ordered : una ≤ max) (room : max - una ≤ 1073741826)
    (near : pos ≤ max + 1073741826) (low : una ≤ pos + 1073741826)
    (still : outstanding st (UInt32.ofNat pos) = true) : una ≤ pos ∧ pos < max := by
  unfold outstanding at still
  rw [start, finish, TcpLayerTopDataProcPos.ofNat32_sub_toNat ordered (by omega),
    Bool.and_eq_true] at still
  obtain ⟨place, from_, to_, same⟩ := lift_of_inRange32 still.2 (by omega)
  have value := congrArg UInt32.toNat same
  simp only [UInt32.toNat_ofNat'] at value
  omega

/-- **`FlightSentOnce` across a run of `Conn::sent`.** -/
theorem FlightSentOnce.after_sent {plan : output.Plan} {dataEnd now : U64} {packet : Tx}
    {mark : SendMore} {textBound : Nat}
    (history : FlightSentOnce law before agreed tr)
    (wf : FlightWf law before.flight before.send.iss.val before.send.una.val
      before.send.max.val textBound)
    (room : before.send.max.val - before.send.una.val ≤ 1073741826)
    (seqLe : plan.seq.val ≤ before.send.max.val) (small : plan.text.val ≤ 65535)
    (textPastIss : 0 < plan.text.val → before.send.iss.val < plan.seq.val)
    (dataValue : dataEnd.val = plan.seq.val + plan.text.val)
    (una : after.send.una = before.send.una) (unaMax : before.send.una.val ≤ before.send.max.val)
    (finAfter : after.send.fin =
      if sentHasFin plan = 0#u64 then before.send.fin else .Sent dataEnd)
    (packets : ∀ {sentAt : U64} {first last : Nat}, HasPacket law after.flight sentAt first last →
      KeptPacket law before after plan sentAt first last ∨
        NewPacket before plan now sentAt first last)
    -- The log before the segment.
    (sync : before.send.iss.val < before.send.max.val →
      (sndState agreed (proj tr)).una = UInt32.ofNat before.send.una.val ∧
      (sndState agreed (proj tr)).nxt = UInt32.ofNat before.send.max.val)
    -- The segment on the wire.
    (time : packet.t = now.val) (wireSeq : packet.seg.header.seq = UInt32.ofNat plan.seq.val)
    (wireLen : 0 < plan.text.val → packet.seg.segLen = plan.text.val + (sentHasFin plan).val)
    (finOne : (sentHasFin plan).val ≤ 1)
    (wireSend : 0 < packet.seg.segLen → streamSend agreed (proj tr) packet.seg = true)
    (unoccupied : ∀ pos, before.send.una.val ≤ pos → pos < before.send.max.val →
      (pos < plan.seq.val ∨ plan.seq.val + plan.text.val + (sentHasSyn plan).val +
        (sentHasFin plan).val ≤ pos) →
      occupies packet.seg (UInt32.ofNat pos) = false)
    (flagsClear : ∀ i pos, i < before.flight.len.val → before.send.una.val ≤ pos →
      (flightGroupAt law before.flight i).1 ≤ pos → pos < (flightGroupAt law before.flight i).2.1 →
      plan.seq.val + plan.text.val ≤ pos →
      pos < plan.seq.val + plan.text.val + (sentHasSyn plan).val + (sentHasFin plan).val → False)
    (finPlace : ∀ at_ : U64, before.send.fin = .Sent at_ → before.send.una.val ≤ at_.val →
      at_.val < before.send.max.val ∧
        (sentHasFin plan = 0#u64 → at_.val < plan.seq.val ∨
          plan.seq.val + plan.text.val + (sentHasSyn plan).val + (sentHasFin plan).val ≤ at_.val))
    (finSame : sentHasFin plan ≠ 0#u64 → ∀ at_ : U64, before.send.fin = .Sent at_ →
      before.send.una.val ≤ at_.val → at_.val = plan.seq.val + plan.text.val) :
    FlightSentOnce law after agreed (tr ++ [.sent packet mark]) := by
  intro sentAt first last held low
  rw [una] at low
  rcases packets held with kept | new
  · obtain ⟨past, ordered, below, short⟩ := kept.old.bounds wf
    obtain ⟨i, s, sent⟩ := history sentAt first last kept.old low
    obtain ⟨start, finish⟩ := sync (by omega)
    have inside := sent.index_lt
    have finStays : FinAfter before last → FinAfter after last := by
      rintro ⟨at_, was, place⟩
      by_cases noFin : sentHasFin plan = 0#u64
      · exact ⟨at_, by rw [finAfter, ite_eq_left noFin]; exact was, place⟩
      · have same := finSame noFin at_ was (by omega)
        exact ⟨dataEnd, by rw [finAfter, ite_eq_right noFin], by omega⟩
    obtain ⟨n, entry⟩ := sent.entry
    refine ⟨i, s, ⟨n, by rw [List.getElem?_append_left inside]; exact entry⟩, sent.time_eq,
      by rw [List.take_append_of_le_length inside.le]; exact sent.stream, sent.seq,
      sent.len.imp_right (And.imp_right finStays), ?_⟩
    by_cases again : sentHasFin plan ≠ 0#u64 ∧ FinAfter before last
    · obtain ⟨hasFin, at_, was, place⟩ := again
      have same := finSame hasFin at_ was (by omega)
      have earlier := (finPlace at_ was (by omega)).1
      refine .inr ⟨?_, finStays ⟨at_, was, place⟩⟩
      rw [kept.finAgain hasFin]
      exact decide_eq_true (show plan.seq.val < before.send.max.val by omega)
    · have noFin (fin : FinAfter before last) : sentHasFin plan = 0#u64 :=
        by_contra fun hasFin => again ⟨hasFin, fin⟩
      refine sent.once.imp (fun once => sentOnce_append once inside
          fun k z m member _ y carried still => ?_)
        (fun ⟨resent, fin⟩ => ⟨(kept.finKept (noFin fin)).trans resent, finStays fin⟩)
      obtain rfl : k = 0 := by simpa using (List.getElem?_eq_some_iff.mp member).1
      cases member
      rw [List.take_zero, List.append_nil] at still
      obtain ⟨pos, rfl, from_, place⟩ := sent.octet ordered short carried
      obtain ⟨fromUna, toMax⟩ :=
        window_of_outstanding start finish unaMax room (by omega) (by omega) still
      refine unoccupied pos fromUna toMax ?_
      rcases place with inPacket | ⟨rfl, fin⟩
      · refine (kept.clear pos from_ inPacket).imp_right fun afterText => ?_
        by_contra within
        obtain ⟨g, present, groupLow, groupHigh⟩ := kept.old.inside
        exact flagsClear g pos present fromUna (groupLow.trans from_) (inPacket.trans_le groupHigh)
          afterText (by omega)
      · obtain ⟨at_, was, rfl⟩ := fin
        exact (finPlace at_ was fromUna).2 (noFin ⟨at_, was, rfl⟩)
  · obtain ⟨atMax, text, rfl, rfl, rfl⟩ := new
    obtain ⟨start, finish⟩ := sync (by have := textPastIss text; omega)
    have length := wireLen text
    refine ⟨tr.length, packet, ⟨mark, by simp⟩, time,
      by rw [List.take_left]; exact wireSend (by omega), wireSeq, ?_, .inl ?_⟩
    · by_cases noFin : sentHasFin plan = 0#u64
      · have none : (sentHasFin plan).val = 0 := congrArg UScalar.val noFin
        exact .inl (by omega)
      · have some : (sentHasFin plan).val ≠ 0 := fun none => noFin (UScalar.eq_of_val_eq none)
        exact .inr ⟨by omega, dataEnd, by rw [finAfter, ite_eq_right noFin], dataValue⟩
    · intro j within other z m _ _ y carried still
      rw [List.length_append, List.length_singleton] at within
      have now_ := still tr.length (by omega) (by omega)
      rw [List.take_left] at now_
      unfold occupies at carried
      rw [wireSeq] at carried
      obtain ⟨pos, from_, to_, rfl⟩ := lift_of_inRange32 carried (by omega)
      have inWindow := window_of_outstanding start finish unaMax room (by omega) (by omega) now_
      omega

end TcpLayerPathRetry
