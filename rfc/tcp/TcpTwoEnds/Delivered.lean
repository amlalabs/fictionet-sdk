import TcpProtoSpec.ReceiveGives
import TcpTwoEnds.Between

/-! # What came in order at one end is what the other end wrote -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream
open Machines.Streams (Side)

variable {M : Type} {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed}
  {iss : Side → UInt32} {out : Nat → Prop} {others : Prop} {log before after : List (Side × Entry M)}

/-- The octets that came in order at `e` are the first ones that the other end wrote. -/
theorem Pair.octets (pair : Pair net cfg a iss out others log) (e : Side) :
    peerOctets (a e) (proj (part e log)) <+: (sendStream (part e.other log)).map some := by
  refine List.prefix_iff_getElem?.mpr fun k inside => ?_
  obtain ⟨v, -, -, value, wrote, -⟩ := pair.octet_at (fun before x after split => (split ▸ pair).between_acked e) inside
    (inside.le.trans (pair.between e).sent)
  rw [List.getElem?_map, wrote, ← List.getElem?_eq_getElem inside, value, Option.map_some]

/-- When no more came in order at `e` after `before`, what RECEIVE gave there in all is the first of what the other program had
written by then. -/
theorem Pair.received_before (pair : Pair net cfg a iss out others (before ++ after)) {e : Side}
    (still : peerOctets (a e) (proj (part e (before ++ after))) = peerOctets (a e) (proj (part e before))) :
    receivedStream (part e (before ++ after)) <+: sendStream (part e.other before) :=
  Received.prefix_of_map_some <|
    (Received.received_prefix (pair.ends e).receives _ [] (List.append_nil _).symm).trans (still ▸ pair.prefix.octets e)

/-- What RECEIVE gave the program at `e` is the first of what the other program wrote. -/
theorem Pair.received (pair : Pair net cfg a iss out others log) (e : Side) : receivedStream (part e log) <+: sendStream (part e.other log) := by
  simpa using Pair.received_before (after := []) (by simpa using pair) (e := e) (by simp)

/-- When `e` has the end of the stream, the other end had closed and `e` has all it wrote. -/
theorem Pair.fin (pair : Pair net cfg a iss out others log) {e : Side} (done : (peerFinSeq (a e) (proj (part e log))).isSome = true) :
    (part e.other log).any Entry.closeCall = true ∧ passed (a e) (part e log) = (sendStream (part e.other log)).length := by
  induction size : log.length using Nat.strong_induction_on generalizing log with
  | _ size ih =>
  subst size
  obtain ⟨peer, b, r, m, c, syn, split, taken, fin, place, low, high⟩ := fin_from (pair.ends e) done
  have process : r.d.action = .process := by simp [Rx.taken] at taken; exact taken.2
  have reset := (split ▸ pair.ends e).not_reset process
  by_cases before_ : (peerFinSeq (a e) (proj b)).isSome = true
  · obtain ⟨before, after, rfl, rfl⟩ := part_split split
    obtain ⟨closed, all⟩ := ih _ (by simp) pair.prefix before_ rfl
    rw [part_append e] at done ⊢
    rw [part_append, passed, (passed_after_fin before_).1, written_before_close (part_append e.other .. ▸ (pair.ends e.other).closed) closed]
    exact ⟨by rw [List.any_append, closed, Bool.true_or], all⟩
  rw [pair.syn_of_reached syn (by simp [reached, done]), finSeqOf_eq _ fin] at place
  obtain ⟨old, y, n, -, rest, -, whole, -, seg, behind, ahead, -⟩ :=
    pair.source (fun before x after split => (split ▸ pair).between_acked e) split process (.inr fin) (Bool.eq_false_of_not_eq_true before_)
      le_rfl place low high (pair.between e).sent (by simp [reached, done])
  obtain ⟨place', closed, all⟩ := sent_fin_at (whole ▸ pair.ends e.other) (whole ▸ pair.iss_of_sent whole (seg ▸ reset) (.inr (seg ▸ fin))) (seg ▸ fin) (seg ▸ reset)
  simp only [lead, flight, mostOnWire] at behind ahead
  have same := same_of_near (place.symm.trans (seg ▸ finSeqOf_eq _ (seg ▸ fin) ▸ place')) (by omega) (by omega)
  rw [whole]
  exact ⟨by rw [List.any_append, closed, Bool.true_or], same.trans all⟩

end TcpProtoSpec.TwoEnds
