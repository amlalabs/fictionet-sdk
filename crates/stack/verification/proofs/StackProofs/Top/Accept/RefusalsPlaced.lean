import StackProofs.Acceptance.DatagramSizes
import StackProofs.Lemmas.RefusedSends
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Control.NamesMost
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # Which SEND of a transport each refusal on IP's record is

IP has the refusals in the order in which it was asked. So the SENDs of UDP that IP has on record as too long (`tooLong`) are
those that came back to the transports as too long, in the same order, and each came back with the length that the record allows
then (`too_long_placed`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open IpLayerTop StackGlue.Poll
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

variable {c : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {e : IpNativeRoutedEv}

private def askedOf : Whole.FromTransport → Option SendRequest
  | .request req => some req
  | _ => none

private def whyOf : Whole.Up → Option StackBoundary.SendRefusal
  | .refused why => some why
  | _ => none

/-- An event that answers as many SENDs without octets as it takes has none, or one with its refusal. A refusal is IP's own, or the
link's for the SEND that IP handed it. -/
private theorem refusal_shape {st st' : IpEvolvedState} (step : IpNativeRoutedStep c st e st')
    (same : ((ipNativeRoutedAbove c e).filterMap askedOf).length = ((ipNativeRoutedUp c e).filterMap whyOf).length) :
    (ipNativeRoutedAbove c e).filterMap askedOf = [] ∧ (ipNativeRoutedUp c e).filterMap whyOf = [] ∧ udpTooLong e = none ∨
      ∃ req why, ipNativeRoutedAbove c e = [.request req] ∧ ipNativeRoutedUp c e = [.refused why] ∧
        udpTooLong e = (if why = .tooLarge ∧ req.protocol = 17 then some req else none) ∧
        (ipNativeRoutedBelow c e = [] ∨ ipNativeRoutedBelow c e = [.unsent why] ∧
          ∃ hop bytes tos, ipNativeRoutedDown c e = [.request hop bytes tos]) := by
  have refused {ev : Whole.Ev} (is_ : wholeEvent e = some ev) {req why}
      (which : (∃ now lookup, ev = .send4Refused now lookup req why) ∨
      (∃ now lookup hop bytes tos, ev = .send4Unsent now lookup req why hop bytes tos) ∨ ev = .send6Refused req why ∨
      ∃ now hop bytes tos, ev = .send6Unsent now req why hop bytes tos) :
      udpTooLong e = if why = .tooLarge ∧ req.protocol = 17 then some req else none := by
    unfold udpTooLong
    rw [is_]
    rcases which with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, rfl⟩ <;> cases why <;> simp
  cases e with
  | evolved e => cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev with
      | send4Refused => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inl ⟨_, _, rfl⟩), .inl rfl⟩
      | send4Unsent => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inl ⟨_, _, _, _, _, rfl⟩)), .inr ⟨rfl, _, _, _, rfl⟩⟩
      | send6Refused => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inr (.inl rfl))), .inl rfl⟩
      | send6Unsent => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))), .inr ⟨rfl, _, _, _, rfl⟩⟩
      | send4 _ _ _ _ _ u | send6 _ _ _ u => cases u <;> (first | exact .inl ⟨rfl, rfl, rfl⟩ | cases same)
      | recv4 _ _ out | recv6 _ _ out | icmp4 _ _ _ out | icmp6 _ _ _ out
      | completeReasm4 _ _ _ out | completeReasmIcmp4 _ _ _ _ out | completeReasm6 _ _ _ out | completeReasmIcmp6 _ _ _ _ out =>
        cases out <;> exact .inl ⟨rfl, rfl, rfl⟩
      | setReassemblyTimeout _ ok => cases ok <;> exact .inl ⟨rfl, rfl, rfl⟩
      | refused lost => cases lost <;> exact .inl ⟨rfl, rfl, rfl⟩
      | _ => exact .inl ⟨rfl, rfl, rfl⟩
    | setting set => cases set with
      | timeout _ ok => cases ok <;> exact .inl ⟨rfl, rfl, rfl⟩
      | _ => exact .inl ⟨rfl, rfl, rfl⟩
    | configuredReconfig6 => obtain ⟨⟨-, -, -, -, ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩⟩, -⟩ := step <;> exact .inl ⟨rfl, rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl, rfl⟩
  | inHost _ ev => cases ev with
    | send4Refused => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inl ⟨_, _, rfl⟩), .inl rfl⟩
    | send4Unsent => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inl ⟨_, _, _, _, _, rfl⟩)), .inl rfl⟩
    | send6Refused => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inr (.inl rfl))), .inl rfl⟩
    | send6Unsent => exact .inr ⟨_, _, rfl, rfl, refused rfl (.inr (.inr (.inr ⟨_, _, _, _, rfl⟩))), .inl rfl⟩
    | send4 _ _ _ _ _ u | send6 _ _ _ u => cases u <;> (first | exact .inl ⟨rfl, rfl, rfl⟩ | cases same)
    | recv4 _ _ out | recv6 _ _ out | icmp4 _ _ _ out | icmp6 _ _ _ out | completeReasm4 _ _ _ out | completeReasmIcmp4 _ _ _ _ out
    | completeReasm6 _ _ _ out | completeReasmIcmp6 _ _ _ _ out =>
        cases out <;> exact .inl ⟨rfl, rfl, rfl⟩
    | setReassemblyTimeout _ ok => cases ok <;> exact .inl ⟨rfl, rfl, rfl⟩
    | refused lost => cases lost <;> exact .inl ⟨rfl, rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl, rfl⟩

/-- A SEND takes no more than one answer. -/
private theorem asked_le {st st' : IpEvolvedState} (step : IpNativeRoutedStep c st e st') :
    ((ipNativeRoutedAbove c e).filterMap askedOf).length ≤ ((ipNativeRoutedUp c e).filterMap whyOf).length := by
  cases e with
  | evolved e => cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> (try cases ‹Lost›) <;>
        first | exact Nat.zero_le _ | exact Nat.le_refl _
    | configuredReconfig6 => obtain ⟨⟨-, -, -, -, ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩⟩, -⟩ := step <;> exact Nat.zero_le _
    | setting set => cases set <;> exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  | inHost _ ev => cases ev <;> (try cases ‹Lost›) <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
  | _ => exact Nat.zero_le _

private theorem same_each {α β γ : Type} {f : α → List β} {g : α → List γ} : ∀ {l : List α},
    (∀ x ∈ l, (f x).length ≤ (g x).length) → (l.flatMap f).length = (l.flatMap g).length → ∀ x ∈ l, (f x).length = (g x).length
  | [], _, _ => List.forall_mem_nil _
  | x :: l, less, same => by
    have rest : (l.flatMap f).length ≤ (l.flatMap g).length := by
      simp only [List.length_flatMap]
      exact List.sum_le_sum fun y here => less y (List.mem_cons_of_mem _ here)
    have head := less x List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append] at same
    exact List.forall_mem_cons.mpr ⟨by omega, same_each (fun y here => less y (List.mem_cons_of_mem _ here)) (by omega)⟩

/-- Each thing that `f` reads in an event, with the event and its number. -/
private def numbered {α : Type} (f : IpNativeRoutedEv → List α) (log : List IpNativeRoutedEv) : List (Nat × IpNativeRoutedEv × α) :=
  log.zipIdx.flatMap fun (e, i) => (f e).map (i, e, ·)

private theorem numbered_values {α : Type} (f : IpNativeRoutedEv → List α) (log : List IpNativeRoutedEv) :
    (numbered f log).map (·.2.2) = log.flatMap f := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 log, List.flatMap_map]
  simp [numbered, List.map_flatMap, Function.comp_def]

/-- What IP handed up, each thing at its place in the record: a refusal as too large names what would have gone there. -/
private theorem ups_placed {h : List IpEv} (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups h)
    (log.flatMap (ipNativeRoutedUp c)))
    (sized : ∀ (i : Nat) (most : U32), (ups h)[i]? = some (.never (.TooLarge most)) → ∃ done e later, log = done ++ e :: later ∧
      (done.flatMap (ipNativeRoutedUp c)).length = i ∧ ipNativeRoutedUp c e ≠ [] ∧ NamesMost c start done e most) :
    List.Forall₂ (fun told x => RfcFormIpReading.ipReading.up told x.2.2 ∧
      ∀ most, told = .never (.TooLarge most) → NamesMost c start (log.take x.1) x.2.1 most) (ups h)
          (numbered (ipNativeRoutedUp c) log) := by
  rw [← numbered_values, List.forall₂_map_right_iff] at up
  obtain ⟨same, each⟩ := List.forall₂_iff_get.mp up
  refine List.forall₂_iff_get.mpr ⟨same, fun k left right => ⟨each k left right, fun most is_ => ?_⟩⟩
  obtain ⟨done, e, later, rfl, rfl, some_, names⟩ := sized k most (List.getElem?_eq_some_iff.mpr ⟨left, is_⟩)
  obtain ⟨u, more, gave⟩ := List.exists_cons_of_ne_nil some_
  have before : (numbered (ipNativeRoutedUp c) done).length = (done.flatMap (ipNativeRoutedUp c)).length := by
    rw [← numbered_values, List.length_map]
  have there : (numbered (ipNativeRoutedUp c) (done ++ e :: later))[(done.flatMap (ipNativeRoutedUp c)).length]? =
      some (done.length, e, u) := by
    rw [numbered, List.zipIdx_append, List.flatMap_append, ← numbered, List.getElem?_append_right before.le, before, Nat.sub_self,
      List.zipIdx_cons, List.flatMap_cons]
    simp [gave]
  obtain ⟨_, is_⟩ := List.getElem?_eq_some_iff.mp there
  rw [List.get_eq_getElem, is_]
  simpa using names

/-- `refused` is on IP's record, and its refusal is IP's own, or the link's for the SEND that IP handed it. -/
def OnRecord (c : fictionet_layer_ip.Config) (log : List IpNativeRoutedEv)
    (refused : Nat × IpNativeRoutedEv × SendRequest) : Prop :=
  refused.2.1 ∈ log ∧ ipNativeRoutedAbove c refused.2.1 = [.request refused.2.2] ∧ (ipNativeRoutedBelow c refused.2.1 = [] ∨
    ipNativeRoutedBelow c refused.2.1 = [.unsent .tooLarge] ∧ ∃ hop bytes tos,
        ipNativeRoutedDown c refused.2.1 = [.request hop bytes tos])

/-- `refused` on IP's record is the SEND `sent.1`, which came back with the length `sent.2`. -/
def CameBack (c : fictionet_layer_ip.Config) (start : IpEvolvedState → Prop) (log : List IpNativeRoutedEv)
    (refused : Nat × IpNativeRoutedEv × SendRequest) (sent : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × U32) : Prop :=
  refused.2.2 = RfcFormIpReading.ipRequestOf sent.1 ∧ NamesMost c start (log.take refused.1) refused.2.1 sent.2

/-- A SEND of UDP that came back as too long, with the length that would have gone. -/
def udpBack (sent : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × fictionet_interface_datagrams.SendRefusal) :
    Option (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × U32) :=
  if sent.1.protocol = 17#u8 then (tooLongMost sent.2).map (sent.1, ·) else none

/-- Such a SEND on the record: what asked for it, and why it was refused. -/
private def tooLongRow (row : (Nat × IpNativeRoutedEv × SendRequest) × Nat × IpNativeRoutedEv × StackBoundary.SendRefusal) :
    Option (Nat × IpNativeRoutedEv × SendRequest) :=
  if row.2.2.2 = .tooLarge ∧ row.1.2.2.protocol = 17 then some (row.2.1, row.2.2.1, row.1.2.2) else none

private theorem forall₂_zip {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {a : List α} {b : List β} {x : List γ}
    {y : List δ}
    (first : List.Forall₂ R a b) (second : List.Forall₂ S x y) :
    List.Forall₂ (fun p q => R p.1 q.1 ∧ S p.2 q.2) (a.zip x) (b.zip y) := by
  induction first generalizing x y with
  | nil => simp
  | cons one _ ih => cases second with
    | nil => simp
    | cons two rest => exact .cons ⟨one, two⟩ (ih rest)

section

variable {h : List IpEv} {Bl Ab Rq Ur Q A : Type}
  {H : List (Calls.Ev _ Ab Rq Ur (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) _ Q A fictionet_interface_datagrams.SendRefusal)}

/-- **The SENDs of UDP that IP has on record as too long are those that came back as too long, in order.** -/
theorem too_long_placed {r : Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    (sides : r.above = ipNativeRoutedAbove c ∧ r.up = ipNativeRoutedUp c) (kept : Kept r RfcFormIpReading.ipReading log h)
    (steps : ∀ e ∈ log, ∃ st st', IpNativeRoutedStep c st e st')
    (sized : ∀ (i : Nat) (most : U32), (ups h)[i]? = some (.never (.TooLarge most)) → ∃ done e later, log = done ++ e :: later ∧
      (done.flatMap (ipNativeRoutedUp c)).length = i ∧ ipNativeRoutedUp c e ≠ [] ∧ NamesMost c start done e most)
    {ci : _ → Bool} {ai : _ → Bool} (linked : LinkedRecords (unlesson ci ai h) H) (answered : Answered H) :
    List.Forall₂ (fun refused sent => OnRecord c log refused ∧ CameBack c start log refused sent) (tooLong log)
        ((refusedSends H).filterMap udpBack) := by
  have above := kept.above
  have up := kept.up
  rw [sides.1] at above
  rw [Rfc.madeUp, sides.2] at up
  -- The requests, in order.
  have asked : (numbered (fun e => (ipNativeRoutedAbove c e).filterMap askedOf) log).map (·.2.2) =
      (requests H).map RfcFormIpReading.ipRequestOf := by
    rw [numbered_values, ← List.filterMap_flatMap, above,
      tookAbove_filterMap (g := fun | .request rq => some (RfcFormIpReading.ipRequestOf rq) | _ => none)
        (by intro _ x; cases x with
          | refusal why => rcases why with ((_ | _) | _) | _ <;> rfl
          | call q => cases q <;> rfl
          | _ => rfl) rfl]
    have down := congrArg (List.filterMap (fun | .request rq => some (RfcFormIpReading.ipRequestOf rq) | _ => none)) linked.down
    rw [aboves_unlesson, List.filterMap_filter, List.filterMap_map, downs, List.filterMap_filterMap] at down
    rw [requests, List.map_filterMap]
    refine Eq.trans ?_ (down.trans (List.filterMap_congr fun e _ => ?_))
    · exact List.filterMap_congr fun x _ => by cases x <;> first | rfl | simp
    · rcases e with _ | _ | _ | _ | _ | (_ | _ | _) <;> rfl
  -- The refusals, in order.
  have told : List.Forall₂ (fun why (x : Nat × IpNativeRoutedEv × StackBoundary.SendRefusal) =>
      x.2.2 = RfcFormIpReading.ipSendRefusalOf why ∧
      ∀ most, why = .TooLarge most → NamesMost c start (log.take x.1) x.2.1 most) (refusals H)
      (numbered (fun e => (ipNativeRoutedUp c e).filterMap whyOf) log) := by
    have placed := ups_placed up sized
    have these : refusals H = (ups h).filterMap fun | .never why => some why | _ => none := by
      have came_ := congrArg (List.filterMap (fun | .never why => some why | _ => none)) linked.up
      rw [ups_unlesson, List.filterMap_filter, List.filterMap_map, came, List.filterMap_filterMap] at came_
      refine Eq.trans ?_ (Eq.trans came_.symm ?_)
      · exact List.filterMap_congr fun e _ => by cases e <;> rfl
      · exact List.filterMap_congr fun x _ => by cases x <;> first | rfl | simp
    have those : numbered (fun e => (ipNativeRoutedUp c e).filterMap whyOf) log =
        (numbered (ipNativeRoutedUp c) log).filterMap fun x => (whyOf x.2.2).map (x.1, x.2.1, ·) := by
      simp [numbered, List.filterMap_flatMap, List.map_filterMap, List.filterMap_map]
    rw [these, those]
    refine List.rel_filterMap (fun told x at_ => ?_) placed
    obtain ⟨read, names⟩ := at_
    obtain ⟨i, e, u⟩ := x
    cases told with
    | never why =>
      cases u <;> first | exact read.elim | exact .some ⟨read, fun most is_ => names most (is_ ▸ rfl)⟩
    | record rec => rcases rec with (_ | _) | _ <;> cases u <;> first | exact read.elim | exact .none
    | answer a => cases a <;> cases u <;> first | exact read.elim | exact .none
  have same := same_each (f := fun e => (ipNativeRoutedAbove c e).filterMap askedOf)
      (g := fun e => (ipNativeRoutedUp c e).filterMap whyOf)
    (l := log) (fun e here => let ⟨_, _, step⟩ := steps e here; asked_le step) (by
      rw [← numbered_values, ← numbered_values, List.length_map, List.length_map, ← told.length_eq, ← answered.lengths,
        ← List.length_map (f := (·.2.2)), asked, List.length_map])
  have rows : tooLong log = ((numbered (fun e => (ipNativeRoutedAbove c e).filterMap askedOf) log).zip
      (numbered (fun e => (ipNativeRoutedUp c e).filterMap whyOf) log)).filterMap tooLongRow := by
    rw [numbered, numbered, zip_flatMap _ fun x here => by simpa using same x.1 (List.fst_mem_of_mem_zipIdx here),
        List.filterMap_flatMap,
      tooLong, List.filterMap_eq_flatMap_toList]
    refine List.flatMap_congr fun ⟨e, i⟩ here => ?_
    have here : e ∈ log := List.fst_mem_of_mem_zipIdx here
    obtain ⟨_, _, step⟩ := steps _ here
    rcases refusal_shape step (same _ here) with ⟨none₁, none₂, is_⟩ | ⟨req, why, asks, gave, is_, -⟩
    · simp [none₁, none₂, is_]
    · simp only [asks, gave, is_]
      by_cases these : why = .tooLarge ∧ req.protocol = 17 <;> simp [askedOf, whyOf, tooLongRow, these]
  refine (List.forall₂_and_left _ _).mpr ⟨fun refused here => ?_, ?_⟩
  · obtain ⟨⟨e, i⟩, among, is_⟩ := List.mem_filterMap.mp here
    obtain ⟨req, too, rfl⟩ := Option.map_eq_some_iff.mp is_
    have inside : e ∈ log := List.fst_mem_of_mem_zipIdx among
    obtain ⟨_, _, step⟩ := steps e inside
    rcases refusal_shape step (same e inside) with ⟨-, -, no⟩ | ⟨_, why, asks, -, is_, from_⟩
    · cases no.symm.trans too
    · rw [too] at is_
      split at is_ <;> cases is_
      rename_i these
      exact ⟨inside, asks, these.1 ▸ from_⟩
  rw [rows, answered.refusedSends_eq]
  have asked := (List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp (List.forall₂_eq_eq_eq ▸ asked)))
  refine List.rel_filterMap (fun row sent at_ => ?_) (forall₂_zip asked told.flip)
  obtain ⟨⟨i, e, req⟩, i', e', why⟩ := row
  obtain ⟨rq, native⟩ := sent
  obtain ⟨rfl, rfl, names⟩ := at_
  have protocol : (RfcFormIpReading.ipRequestOf rq).protocol = 17 ↔ rq.protocol = 17#u8 :=
    ⟨fun is_ => UScalar.eq_of_val_eq is_, fun is_ => congrArg UScalar.val is_⟩
  by_cases udp : rq.protocol = 17#u8
  · cases native <;> simp only [tooLongRow, udpBack, tooLongMost, RfcFormIpReading.ipSendRefusalOf, protocol, udp, ite_true,
      reduceCtorEq,
      false_and, ite_false, true_and, Option.map_none, Option.map_some]
    all_goals first | exact .none | exact .some ⟨rfl, names _ rfl⟩
  · simp only [tooLongRow, udpBack, protocol, udp, and_false, ite_false]
    exact .none

end

#print axioms too_long_placed

end StackAccept
