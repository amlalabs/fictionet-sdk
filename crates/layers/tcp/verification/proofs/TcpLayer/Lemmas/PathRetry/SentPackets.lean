import TcpLayer.Lemmas.Flight.Packet
import TcpLayer.CoreProofs.SentFlight

/-! # The packets with a send time across the table writes of a sent segment

A resend leaves only old packets clear of its range (`PacketsKept`); a record of new data adds
at most the segment's own text, with the time it went. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (HasPacket OnceKept FlightRecordPost)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Each packet of `after` with a send time is one of `before` with no octet in
`[start, finish)`. -/
def PacketsKept (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (start finish : Nat) : Prop :=
  ∀ {sentAt : U64} {first last : Nat}, HasPacket law after sentAt first last →
    HasPacket law before sentAt first last ∧
      ∀ pos, first ≤ pos → pos < last → pos < start ∨ finish ≤ pos

theorem PacketsKept.of_once {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {start finish : Nat} (kept : OnceKept law before after start finish) :
    PacketsKept law before after start finish := by
  intro _ _ _ packet
  obtain ⟨old, clear⟩ := kept.packet packet
  exact ⟨old, fun pos low high => clear.imp (by omega) (by omega)⟩

/-- The packet `[first, last)` is the new text of `plan`, sent at `now`. -/
structure NewPacket (row : conn.Conn B E) (plan : output.Plan) (now sentAt : U64)
    (first last : Nat) : Prop where
  atMax : row.send.max.val ≤ plan.seq.val
  text : 0 < plan.text.val
  first_eq : first = plan.seq.val
  last_eq : last = plan.seq.val + plan.text.val
  time_eq : sentAt = now

/-- The packets after `Flight::record` of the text `[start, finish)` at or past SND.MAX. -/
theorem FlightRecordPost.newPacket {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {row : conn.Conn B E} {plan : output.Plan} {now finish len : U64}
    {iss una maxBound textBound : Nat}
    (post : FlightRecordPost law before after
      { start := greater plan.seq row.send.max, «end» := finish, packet_len := len,
        sent_at := sentOnceAt row plan now })
    (wf : FlightWf law before iss una maxBound textBound)
    (stop : finish.val = plan.seq.val + plan.text.val)
    (some_text : (greater plan.seq row.send.max).val < finish.val)
    (length : len.val = finish.val - (greater plan.seq row.send.max).val)
    {sentAt : U64} {first last : Nat} (packet : HasPacket law after sentAt first last) :
    HasPacket law before sentAt first last ∨ NewPacket row plan now sentAt first last := by
  refine (post.packet (by dsimp only; omega) (fun g held => ?_) (by dsimp only; omega) packet).imp_right
    fun ⟨start_, finish_, time⟩ => ?_
  · obtain ⟨⟨_, _, ordered, whole, _, _⟩, _⟩ := wf.each held
    exact ⟨ordered.le, whole⟩
  · dsimp only at start_ finish_ time
    have known := packet.1
    rw [time] at known
    have fresh : ¬ plan.seq < row.send.max := fun again => known (ite_eq_left again)
    have atMax : row.send.max.val ≤ plan.seq.val := Nat.le_of_not_lt fresh
    have value := greater_val plan.seq row.send.max
    exact ⟨atMax, by omega, by omega, by omega, time.trans (ite_eq_right fresh)⟩

end TcpLayerPathRetry
