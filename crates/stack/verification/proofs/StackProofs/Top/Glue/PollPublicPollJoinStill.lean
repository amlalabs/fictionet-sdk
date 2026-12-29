import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollPublicPollJoinTimed
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Driven.IfaceChain
import StackProofs.Lemmas.IpLessons

/-! # IP below a transport, with no packet of its own

A frame that arrives, a pull of Link and a step of TCP or UDP call IP, but never its
`prepare`. So in those steps IP sends none of the messages it owes. To say so, the layers
are composed over IP with a `prepare` that has nothing: every other call is IP's own. A
relation of IP's log and history then goes on with one more fact, that the owed messages
the log sends are the same as before. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Still

variable {S Bl Ab Rf Ur Rq Rd N K : Type}

/-- A layer that has no output of its own. Every other call is the layer's. -/
abbrev stillTakes (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) : layer.Takes S Bl Ab Rf Ur Rq Rd N K :=
  { m with LayerInst := { m.LayerInst with prepare := fun s _ => ok (none, s) } }

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {Q A : Type} {backUp : Ur → Ab → Prop}
  {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}

theorem HeldOn.still {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} (held : HeldOn m backUp Inv s h now) :
    HeldOn (stillTakes m) backUp Inv s h now := ⟨held.drop, held.held⟩

end Still

/-- IP with no packet of its own. -/
abbrev ipStill (R MB : Usize) := stillTakes (StackDriven.Prepare.ipTakes R MB)

/-- Link with that IP. -/
abbrev networkStill (lm : _root_.Link.Calls.LinkMemory) (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes (ipStill R MB) (ipStill R MB).LayerInst lm.takes
    StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns R MB)

/-- What passed is one datagram from above and its packet, or has no packet handed down. -/
def IpSendsOwn (more : List PollIpEv) : Prop :=
  (∀ below octets, (.down (.unit below octets) : PollIpEv) ∉ more) ∨
    ∃ asked payload below octets, more = [.above (.unit asked payload), .down (.unit below octets)]

section Since

variable {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List PollIpEv → Prop} {C : StackDriven.IpState R MB → Prop}
  {out : List (Nat × StackBoundary.Frame)} {T : U64}

local notation "IpRules" => ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀

/-- A relation of IP, and the owed messages its log sends. -/
def IpOwedSent (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List PollIpEv → Prop)
    (out : List (Nat × StackBoundary.Frame)) (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv)
    (h : List PollIpEv) : Prop := Rel s l h ∧ ipOwedOutputs l = out

/-- IP went on from `l₀` and `h₀` by calls at `T`, and `C` holds of it. -/
abbrev IpWith {B U W D : Type} (r : Rfc IpNativeRoutedEv B U W D) (T : U64) (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List PollIpEv → Prop)
    (C : StackDriven.IpState R MB → Prop) (l₀ : List IpNativeRoutedEv) (h₀ : List PollIpEv)
    (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop := LayerTimed Rel r T l₀ h₀ s h ∧ C s

variable (kept : ∀ {s l h}, Rel s l h → Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)

include kept in
/-- IP goes on from the point it has reached, and sends no owed message. -/
theorem IpWith.owedSent {s s' : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h₀ h more : List PollIpEv}
    (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h)) (st : Stamped IpRules l₀ T (l₀ ++ l))
    (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s' more)
    (own : IpSendsOwn more) : IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s' (h ++ more) := by
  obtain ⟨⟨es, rel, since⟩, clock⟩ := next
  have shows := IpLogShows.of_kept (kept here.1) (kept rel)
  have quiet : ipOwedOutputs es = [] := by
    rcases own with none_ | ⟨_, _, _, _, rfl⟩
    · refine shows.no_unit (List.filterMap_eq_nil_iff.mpr fun item listed => ?_)
      obtain ⟨ev, there, down⟩ := List.mem_filterMap.mp listed
      cases ev <;> cases down
      cases item with
      | unit below octets => exact (none_ below octets there).elim
      | _ => rfl
    · exact shows.send
  refine ⟨⟨l ++ es, ⟨by simpa only [List.append_assoc] using rel, ?_⟩, by
    simpa only [List.append_assoc] using st.trans since⟩, clock⟩
  rw [← List.append_assoc, ipOwedOutputs_append, quiet, List.append_nil]
  exact here.2

variable {bound : Nat} {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {backUp : PollIpRefusal → PollIpUp → Prop} {sized : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
  {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop} {okT : U64 → Prop}

local notation "ipT" => StackDriven.Prepare.ipTakes R MB

variable {arrivalOk : fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {ready : Option (StackDriven.IpState R MB → Prop)}

include kept in
private theorem heldOwed {s s' : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h₀ h more : List PollIpEv} {now : U64}
    (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h)) (st : Stamped IpRules l₀ T (l₀ ++ l)) (own : ∀ below octets, (.down (.unit below octets) : PollIpEv) ∉ more)
    (held : HeldOn ipT backUp (IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h)) s' more now) :
    HeldOn (ipStill R MB) backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) s' (h ++ more) now := by
  have on {s'' : StackDriven.IpState R MB} {rest : List PollIpEv} (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s'' (more ++ rest))
      (quiet : ∀ below octets, (.down (.unit below octets) : PollIpEv) ∉ rest) :
      IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s'' (h ++ more ++ rest) := by
    rw [List.append_assoc]
    exact IpWith.owedSent kept here st next (.inl fun below octets listed =>
      (List.mem_append.mp listed).elim (own below octets) (quiet below octets))
  refine ⟨?_, ?_⟩
  · obtain ⟨s'', ran, next⟩ := held.drop
    exact ⟨s'', ran, on next (by simp)⟩
  · obtain ⟨record, ran, each⟩ := held.held
    refine ⟨record, ran, fun x is => ?_⟩
    obtain ⟨⟨s'', ran', next⟩, refused⟩ := each x is
    refine ⟨⟨s'', ran', on next (by simp)⟩, fun why holds => ?_⟩
    obtain ⟨k, hold, s₃, ran₃, next₃⟩ := refused why holds
    exact ⟨k, hold, s₃, ran₃, on next₃ (by simp)⟩

private theorem answer_down {x : layer.Arrival PollIpUp fictionet_interface_packets.Taken}
    {ls : List (Told PollIpUp _ _)} {b : fictionet_interface_packets.ToIp (Slice U8)} :
    ∀ below octets, (.down (.unit below octets) : PollIpEv) ∉ (.below b :: answer x ++ ls.map Ev.lost : List PollIpEv) := by
  cases x <;> simp [answer]

include kept in
/-- **IP's laws since any point of its history are the laws of the IP with no packet of its
own**, and the owed messages the log sends stay the same. -/
theorem lawful_still (laws : ∀ l₀ h₀, Lawful ipT (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB)) bound back backUp (IpWith IpRules T Rel C l₀ h₀) sized sizedDown okT (fun _ _ => False)
      arrivalOk ready) (l₀ : List IpNativeRoutedEv) (h₀ : List PollIpEv) :
    Lawful (ipStill R MB) (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB)) bound back backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) sized sizedDown okT
      (fun _ _ => False) arrivalOk ready := by
  have start {s : StackDriven.IpState R MB} {l h} (rel : Rel s (l₀ ++ l) (h₀ ++ h)) (clock : C s) :
      IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s [] := ⟨.start rel, clock⟩
  have silent {s s' : StackDriven.IpState R MB} {l h} (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h))
      (st : Stamped IpRules l₀ T (l₀ ++ l)) (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s' []) : IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s' h := by
    simpa only [List.append_nil] using IpWith.owedSent kept here st next (.inl (by simp))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s h now time b ok ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨a, s', ran, hands, went⟩ := (laws _ _).arrive now time b ok (start here.1 clock)
    refine ⟨a, s', ran, hands, went.imp ?_ ?_⟩
    · rintro ⟨ls, reached, held⟩
      refine ⟨ls, fun settled => ?_, fun is => ?_⟩
      · rw [List.append_assoc]
        exact IpWith.owedSent kept here st (by simpa only [List.nil_append] using reached settled) (.inl answer_down)
      · rw [List.append_assoc]
        exact heldOwed kept here st answer_down (by simpa only [List.nil_append] using held is)
    · rintro ⟨is, reached⟩
      exact ⟨is, IpWith.owedSent kept here st reached (.inl (by simp))⟩
  · rintro s h now time ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨x, s', ran, next⟩ := (laws _ _).pull now time (start here.1 clock)
    exact ⟨x, s', ran, IpWith.owedSent kept here st next (.inl (by cases x <;> simp [pulled]))⟩
  · rintro s h now time q asked ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨x, s', ran, next⟩ := (laws _ _).call now time q asked (start here.1 clock)
    exact ⟨x, s', ran, IpWith.owedSent kept here st next (.inl (by simp))⟩
  · rintro s h rq ⟨⟨l, here, st⟩, clock⟩
    refine withArrivalEvidence_map ?_ ((laws _ _).header rq (start here.1 clock))
    rintro ⟨o, prepared, ran, next, again, now_, never⟩
    refine ⟨o, prepared, ran, silent here st next, again, fun hd is => ?_, fun why is now time =>
      IpWith.owedSent kept here st (never why is now time) (.inl (by simp))⟩
    obtain ⟨len, least, wraps, refusals⟩ := now_ hd is
    refine ⟨len, least, fun now time room fits size => ?_, fun why selected => ?_⟩
    · obtain ⟨s', written, ran', length, body, sized, next'⟩ := wraps now time room fits size
      exact ⟨s', written, ran', length, body, sized, IpWith.owedSent kept here st next' (.inr ⟨_, _, _, _, rfl⟩)⟩
    · obtain ⟨g, answered, next'⟩ := refusals why selected
      exact ⟨g, answered, fun now time => IpWith.owedSent kept here st (next' now time) (.inl (by simp))⟩
  · rintro s h now time rq ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨s', ran, next⟩ := (laws _ _).want now time rq (start here.1 clock)
    exact ⟨s', ran, silent here st next⟩
  · rintro s h now _ here
    exact ⟨none, s, h, rfl, .refl h, here, fun _ no => nomatch no⟩
  · rintro s h ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨s', ran, next⟩ := (laws _ _).unblocked (start here.1 clock)
    exact ⟨s', ran, silent here st next⟩
  · rintro s h ⟨⟨l, here, st⟩, clock⟩
    exact (laws _ _).wake (start here.1 clock)

include kept in
/-- The same for a record handed up and refused. -/
theorem answers_still (laws : ∀ l₀ h₀, Answers ipT backUp (IpWith IpRules T Rel C l₀ h₀) okT arrivalOk) (l₀ : List IpNativeRoutedEv)
    (h₀ : List PollIpEv) : Answers (ipStill R MB) backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) okT arrivalOk := by
  refine ⟨?_, ?_⟩
  · rintro s h s' now time b x why ok ⟨⟨l, here, st⟩, clock⟩ ran holds
    obtain ⟨s'', ran', next⟩ := (laws (l₀ ++ l) (h₀ ++ h)).refused now time b x why ok (h := []) ⟨.start here.1, clock⟩ ran holds
    exact ⟨s'', ran', IpWith.owedSent kept here st next (.inl (by simp))⟩
  · rintro s h s' now time x why ⟨⟨l, here, st⟩, clock⟩ ran holds
    obtain ⟨s'', ran', next⟩ := (laws (l₀ ++ l) (h₀ ++ h)).pulled now time x why (h := []) ⟨.start here.1, clock⟩ ran holds
    exact ⟨s'', ran', IpWith.owedSent kept here st next (.inl (by simp))⟩

/-- IP's calls of a join that cross nothing. -/
theorem IpBoundaryWitness.still (w : IpBoundaryWitness R MB Rel) : IpBoundaryWitness R MB (IpOwedSent Rel out) where
  deferredFor retry deferred rel := by
    obtain ⟨v, ran, next⟩ := w.deferredFor retry deferred rel.1
    exact ⟨v, ran, next, rel.2⟩
  lowerProgress rel := by
    obtain ⟨v, ran, next⟩ := w.lowerProgress rel.1
    exact ⟨v, ran, next, rel.2⟩
  takeFailedV6 rel := by
    obtain ⟨o, v, ran, next⟩ := w.takeFailedV6 rel.1
    exact ⟨o, v, ran, next, rel.2⟩
  recordFailed t rel := ⟨w.recordFailed t rel.1, rel.2⟩
  recordWaiting t rel := ⟨w.recordWaiting t rel.1, rel.2⟩

#print axioms lawful_still
#print axioms answers_still

end Since

end StackGlue.Poll
