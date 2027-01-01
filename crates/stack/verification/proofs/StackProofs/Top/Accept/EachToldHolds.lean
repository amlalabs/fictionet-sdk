import StackProofs.Top.Accept.InOnePieceHolds
import StackProofs.Top.Accept.LinkCarries
import StackProofs.Top.Accept.RefusalsPlaced
import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Glue.PollNetTraceCrossingOne
import StackProofs.Top.Glue.TransportProtocolNumbers

/-! # Of each datagram that IP refused as too long its socket was told

The refusals of UDP's SENDs on IP's record are those that came back to UDP (`too_long_placed`), and at a state with no report
owed the sockets were told of all of these (`UdpTooLongTold`). Link refuses none of them as too large (`LinkCarries`), so the
length named is IP's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open IpLayerTop StackGlue.Poll StackAccept

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {r : Records}

private theorem forall₂_through {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {a : List α} {b : List β} {c : List γ}
    (first : List.Forall₂ R a b) (second : List.Forall₂ S b c) : List.Forall₂ (fun x z => ∃ y, R x y ∧ S y z) a c := by
  induction first generalizing c with
  | nil => cases second; exact .nil
  | cons one _ ih => cases second with | cons two rest => exact .cons ⟨_, one, two⟩ (ih rest)

private theorem filterMap_right {α β : Type} {f : α → Option β} {all left right : List α} (merged : Interleave all left right)
    (none_ : ∀ x ∈ left, f x = none) : all.filterMap f = right.filterMap f := by
  induction merged with
  | nil => rfl
  | left x _ ih =>
    rw [List.filterMap_cons_none (none_ x List.mem_cons_self), ih fun y here => none_ y (List.mem_cons_of_mem _ here)]
  | right x _ ih => rw [List.filterMap_cons, List.filterMap_cons, ih none_]

/-- What TCP asks IP to send is of its own protocol. -/
private theorem tcp_request (reached : PublicReached p state m) {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (here : .down (.request rq) ∈ m.tcpEvents) : rq.protocol = 6#u8 := by
  obtain ⟨d, -, reads⟩ := forall₂_left_mem reached.crossed.tcp.down (List.mem_filterMap.mpr ⟨_, here, rfl⟩)
  cases d with
  | reply => exact reads.2.2.1
  | conn _ _ seg => cases seg <;> first | exact reads.2.2.1 | exact reads.elim

/-- **`EachTold`, of the records `r`.** -/
theorem each_told (reached : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (carries : LinkCarries m)
    (unowed : state.sockets.udp.udp.send_error = none) : EachTold s r := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨crossed, H, crossing, -, linked, -, sides⟩ := reached.crossed.upper
  obtain ⟨_, -, -, _, waits, crossing', told, slot, -⟩ := reached.udp.ledger
  obtain rfl := crossing.unique crossing'
  obtain rfl : waits = none := by simpa [unowed] using slot
  rw [Option.toList_none, List.append_nil] at told
  have placed := too_long_placed ⟨rfl, rfl⟩ at_.kept (fun e here => by
    obtain ⟨i, read⟩ := List.getElem?_of_mem here
    obtain ⟨st, st', -, step, -⟩ := ip_before reached records holds (records.ipLog ▸ read)
    exact ⟨st, st', holds.ip ▸ step⟩) at_.passed.sized linked sides.pair
  have udp : (refusedSends H).filterMap udpBack = tooLongSends crossed := by
    rw [filterMap_right sides.back fun sent here => ?_, tooLongSends]
    · refine List.filterMap_congr fun ⟨rq, why⟩ here => ?_
      cases most : tooLongMost why with
      | none => simp [udpBack, most]
      | some most' =>
        obtain ⟨_, -, -, _, -, asked⟩ := forall₂_left_mem told
          (List.mem_filterMap.mpr ⟨_, here, by simp only [most]; rfl⟩)
        have protocol : rq.protocol = 17#u8 := asked.protocol.trans udp_protocol_number
        rw [udpBack, ite_eq_left protocol]
    · rw [sides.first.refusedSends_eq] at here
      obtain ⟨e, there, is_⟩ := List.mem_filterMap.mp (List.of_mem_zip here).1
      split at is_ <;> cases is_
      rw [udpBack, ite_eq_right (by rw [tcp_request reached there]; decide)]
  have ended : toldTooLarge r.ended = tooLongEnds m.ended := by
    rw [records.ended, toldTooLarge, List.filterMap_map]
    refine List.filterMap_congr fun ⟨_, outcome⟩ _ => ?_
    cases outcome with
    | reported why => cases why <;> rfl
    | _ => rfl
  rw [udp] at placed
  rw [EachTold, ended, records.ipLog]
  refine (forall₂_through placed told).imp ?_
  rintro ⟨i, e, req⟩ ⟨_, most⟩ ⟨⟨rq, _⟩, ⟨⟨here, above, from_⟩, is_, names⟩, less, entry, read, asked⟩
  obtain rfl : req = _ := is_
  obtain ⟨_, _, -, aligned⟩ := reached.udp.aligned
  have own : ipNativeRoutedBelow m.base.ipCfg e = [] := from_.resolve_right fun ⟨why, _, _, _, gave⟩ =>
    carries.carried e here _ _ _ _ (above ▸ List.mem_singleton_self _) gave why
  obtain ⟨st, run, size⟩ := names _ above own fun x inside => reached.covered x (List.mem_of_mem_take inside)
  refine ⟨⟨datagramOf entry.accepted, rq, ?_, asked.asksIp, rfl⟩, st, ?_, ?_⟩
  · rw [records.udpLog.accepted_eq, ← aligned.sends, List.map_map, List.getElem?_map, read]; rfl
  · change ControlRun s.ip (ipStart s) (r.ipLog.take i) st
    rw [records.ipLog]
    exact holds.control run
  · rw [← holds.ip] at size
    exact less.trans (congrArg (· - _) (Nat.eq_sub_of_add_eq size))

#print axioms each_told

end StackAcceptJoin
