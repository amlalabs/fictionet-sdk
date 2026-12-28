import TcpLayer.Inv.PathRetry.InertEntries
import TcpLayer.Lemmas.Flight.Packet

/-! # The segment behind each packet with a send time

`FlightSentOnce` ties the packet table to the log for RTT measurement (RFC 6298
section 3, Karn's algorithm): each packet the table holds with a send time went
in one segment of the log at that time, with our FIN after the text or not, and
no octet of that segment went again; when the FIN did, `fin_resent` says so. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerFlight (HasPacket)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E} {agreed : Agreed}
  {tr es : List (Entry Message)}

/-- `row` sent its FIN right after `last`. -/
def FinAfter (row : conn.Conn B E) (last : Nat) : Prop :=
  ∃ at_, row.send.fin = .Sent at_ ∧ at_.val = last

/-- The segment `s` at log index `i` carried the packet `[first, last)` at `time`, once. -/
structure PacketSentOnce (row : conn.Conn B E) (agreed : Agreed) (tr : List (Entry Message))
    (time first last i : Nat) (s : Tx) : Prop where
  entry : ∃ n, tr[i]? = some (.sent s n)
  time_eq : s.t = time
  stream : streamSend agreed (proj (tr.take i)) s.seg = true
  seq : s.seg.header.seq = UInt32.ofNat first
  len : s.seg.segLen = last - first ∨ (s.seg.segLen = last - first + 1 ∧ FinAfter row last)
  once : sentOnce agreed tr i s ∨ (row.flight.fin_resent = true ∧ FinAfter row last)

/-- Each packet past SND.UNA with a send time went in one segment, once. -/
def FlightSentOnce (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (agreed : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∀ sentAt first last, HasPacket law row.flight sentAt first last → row.send.una.val < last →
    ∃ i s, PacketSentOnce row agreed tr sentAt.val first last i s

theorem PacketSentOnce.index_lt {row : conn.Conn B E} {time first last i : Nat} {s : Tx}
    (sent : PacketSentOnce row agreed tr time first last i s) : i < tr.length := by
  obtain ⟨n, entry⟩ := sent.entry
  exact (List.getElem?_eq_some_iff.mp entry).1

/-- A segment sent once stays so when the entries that follow resend none of its octets still
outstanding. -/
theorem sentOnce_append {i : Nat} {s : Tx} (once : sentOnce agreed tr i s) (within : i < tr.length)
    (clear : ∀ k z m, es[k]? = some (.sent z m) →
      streamSend agreed (proj (tr ++ es.take k)) z.seg = true → ∀ y, occupies s.seg y = true →
      outstanding (sndState agreed (proj (tr ++ es.take k))) y = true → occupies z.seg y = false) :
    sentOnce agreed (tr ++ es) i s := by
  intro j _ other z m entry stream y carried still
  by_cases old : j < tr.length
  · rw [List.getElem?_append_left old] at entry
    rw [List.take_append_of_le_length old.le] at stream
    refine once j old other z m entry stream y carried fun l low high => ?_
    have now := still l low high
    rwa [List.take_append_of_le_length (by omega)] at now
  · have now := still j (by omega) (by omega)
    have split : (tr ++ es).take j = tr ++ es.take (j - tr.length) := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt old)]
    rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at entry
    rw [split] at stream now
    exact clear _ z m entry stream y carried now

/-- The frame of `FlightSentOnce`: no new packet, SND.UNA not lower, the FIN flag and the sent FIN
kept, and later entries that carry no position. -/
theorem FlightSentOnce.frame (history : FlightSentOnce law before agreed tr)
    (packets : ∀ {sentAt first last}, HasPacket law after.flight sentAt first last →
      HasPacket law before.flight sentAt first last)
    (una : before.send.una.val ≤ after.send.una.val)
    (resent : after.flight.fin_resent = before.flight.fin_resent)
    (fin : ∀ at_ : U64, after.send.fin = .Sent at_ ↔ before.send.fin = .Sent at_)
    (inert : Inert es) : FlightSentOnce law after agreed (tr ++ es) := by
  intro sentAt first last packet low
  obtain ⟨i, s, sent⟩ := history sentAt first last (packets packet) (una.trans_lt low)
  have inside := sent.index_lt
  have finKept : FinAfter before last → FinAfter after last :=
    fun ⟨at_, was, place⟩ => ⟨at_, (fin at_).mpr was, place⟩
  obtain ⟨n, entry⟩ := sent.entry
  refine ⟨i, s, ⟨n, by rw [List.getElem?_append_left inside]; exact entry⟩, sent.time_eq,
    by rw [List.take_append_of_le_length inside.le]; exact sent.stream, sent.seq,
    sent.len.imp_right (And.imp_right finKept),
    sent.once.imp (fun once => sentOnce_append once inside fun k z m member stream y _ _ => ?_)
      (And.imp resent.trans finKept)⟩
  have none := not_stream_occupies (a := agreed) (p := proj (tr ++ es.take k)) (y := y)
    (inert _ (List.mem_of_getElem? member) z m rfl)
  rwa [stream, Bool.true_and] at none

/-- The frame of `FlightSentOnce` for the same table, SND.UNA and sent FIN. -/
theorem FlightSentOnce.kept (history : FlightSentOnce law before agreed tr)
    (tracked : after.flight = before.flight) (una : after.send.una = before.send.una)
    (fin : ∀ at_ : U64, after.send.fin = .Sent at_ ↔ before.send.fin = .Sent at_)
    (inert : Inert es) : FlightSentOnce law after agreed (tr ++ es) :=
  history.frame (fun packet => tracked ▸ packet) (by rw [una]) (by rw [tracked]) fin inert

/-- `FlightSentOnce.kept` under the same log. -/
theorem FlightSentOnce.of_row (history : FlightSentOnce law before agreed tr)
    (tracked : after.flight = before.flight) (una : after.send.una = before.send.una)
    (fin : after.send.fin = before.send.fin) : FlightSentOnce law after agreed tr := by
  simpa using history.kept tracked una (fun _ => by rw [fin]) Inert.nil

/-- A table that holds no packet. -/
theorem FlightSentOnce.of_empty {row : conn.Conn B E} (empty : row.flight.len.val = 0) :
    FlightSentOnce law row agreed tr := by
  rintro _ _ _ ⟨_, g, held, _⟩ _
  obtain ⟨k, present, _⟩ := TcpLayerFlight.mem_flightGroups.mp held
  omega

end TcpLayerPathRetry
