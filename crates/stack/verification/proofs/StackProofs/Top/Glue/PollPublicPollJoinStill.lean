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
open _root_.Ip.Calls (IpMemory)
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
abbrev ipStill (im : IpMemory) := stillTakes (StackDriven.Prepare.ipTakes im)

/-- Link with that IP. -/
abbrev networkStill (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes (ipStill im) (ipStill im).LayerInst lm.takes
    StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns im)

section Since

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {Rel : StackDriven.IpState im → List IpNativeRoutedEv → List PollIpEv → Prop} {C : StackDriven.IpState im → Prop}
  {out : List IpNativeRoutedEv} {T : U64}

local notation "IpRules" => ipOwnClockRfc c₀ e4₀ g4 g6 six₀

/-- A relation of IP, and the events of its log that are no turn's and no arrival's (`offTurn`). -/
def IpOwedSent (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List PollIpEv → Prop)
    (out : List IpNativeRoutedEv) (s : StackDriven.IpState im) (l : List IpNativeRoutedEv)
    (h : List PollIpEv) : Prop := Rel s l h ∧ ipOffTurn l = out

/-- IP went on from `l₀` and `h₀` by calls at `T`, and `C` holds of it. -/
abbrev IpWith {B U W D : Type} (r : Rfc IpNativeRoutedEv B U W D) (T : U64) (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List PollIpEv → Prop)
    (C : StackDriven.IpState im → Prop) (l₀ : List IpNativeRoutedEv) (h₀ : List PollIpEv)
    (s : StackDriven.IpState im) (h : List PollIpEv) : Prop := LayerTimed Rel r T l₀ h₀ s h ∧ C s

variable (kept : ∀ {s l h}, Rel s l h → Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)

/-- IP goes on from the point it has reached by events that send no owed message. -/
private theorem IpWith.silent {s s' : StackDriven.IpState im} {l₀ l es : List IpNativeRoutedEv} {h₀ h more : List PollIpEv}
    (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h)) (st : Stamped IpRules l₀ T (l₀ ++ l))
    (rel : Rel s' (l₀ ++ l ++ es) (h₀ ++ h ++ more)) (since : Stamped IpRules (l₀ ++ l) T (l₀ ++ l ++ es)) (clock : C s')
    (quiet : ipOffTurn es = []) : IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s' (h ++ more) := by
  refine ⟨⟨l ++ es, ⟨by simpa only [List.append_assoc] using rel, ?_⟩, by
    simpa only [List.append_assoc] using st.trans since⟩, clock⟩
  rw [← List.append_assoc, ipOffTurn_append, quiet, List.append_nil]
  exact here.2

include kept in
/-- IP goes on from the point it has reached and hands nothing down, so it sends no owed message. -/
theorem IpWith.owedSent {s s' : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h₀ h more : List PollIpEv}
    (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h)) (st : Stamped IpRules l₀ T (l₀ ++ l))
    (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s' more)
    (none_ : packetsDown more = [] ∧ setsHostCalls more = []) :
    IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s' (h ++ more) := by
  obtain ⟨⟨es, rel, since⟩, clock⟩ := next
  refine IpWith.silent here st rel since clock ((IpLogShows.of_kept (kept here.1) (kept rel)).on_turn none_)

variable {bound : Nat} {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {backUp : PollIpRefusal → PollIpUp → Prop} {sized : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading → Nat → Prop}
  {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop} {okT : U64 → Prop}

local notation "ipT" => StackDriven.Prepare.ipTakes im

/-- A datagram that IP wraps for the link puts nothing on the record that crosses inside the host. -/
def WrapsOutside (r : Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down) (T : U64)
    (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List PollIpEv → Prop) (C : StackDriven.IpState im → Prop)
    (sized : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading → Nat → Prop) (okT : U64 → Prop) : Prop :=
  ∀ {s prepared s' l h rq hd now out out'}, Rel s l h → C s → okT now → (ipT).LayerInst.header s rq = ok (.Now hd, prepared) →
    hd.len.val ≤ Slice.length out → sized rq (out.length - hd.len.val) → (ipT).LayerInst.wrap prepared now rq out = ok (s', out') →
    ∃ es, Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down
        (.unit hd.requested (pad hd.least.val out'.val))]) ∧
      es.any StackAccept.insideOnly = false ∧ Stamped r l T (l ++ es)

/-- A datagram of a transport that the link refuses is an event of that turn. -/
def RefusesOutside (r : Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down) (T : U64)
    (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List PollIpEv → Prop) (okT : U64 → Prop) : Prop :=
  ∀ {s prepared l h rq hd now why g} (selected : Bool), Rel s l h → okT now → (ipT).LayerInst.header s rq = ok (.Now hd, prepared) →
    headerRefusal (ipT).LayerInst prepared hd.len selected why = ok g →
    ∃ es, Rel prepared (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never g)]) ∧
      ipOffTurn es = [] ∧ Stamped r l T (l ++ es)

variable {arrivalOk : fictionet_interface_packets.ToIp (Slice U8) → Prop}
  {ready : Option (StackDriven.IpState im → Prop)}

include kept in
private theorem heldOwed {s s' : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h₀ h more : List PollIpEv} {now : U64}
    (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h)) (st : Stamped IpRules l₀ T (l₀ ++ l))
        (own : packetsDown more = [] ∧ setsHostCalls more = [])
    (held : HeldOn ipT backUp (IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h)) s' more now) :
    HeldOn (ipStill im) backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) s' (h ++ more) now := by
  have on {s'' : StackDriven.IpState im} {rest : List PollIpEv} (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s'' (more ++ rest))
      (quiet : packetsDown rest = [] ∧ setsHostCalls rest = []) :
      IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s'' (h ++ more ++ rest) := by
    rw [List.append_assoc]
    exact IpWith.owedSent kept here st next ⟨by
      rw [packetsDown, downs_append, List.filter_append]; exact List.append_eq_nil_iff.mpr ⟨own.1, quiet.1⟩,
      by rw [setsHostCalls, List.filterMap_append]; exact List.append_eq_nil_iff.mpr ⟨own.2, quiet.2⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨s'', ran, next⟩ := held.drop
    exact ⟨s'', ran, on next ⟨rfl, rfl⟩⟩
  · obtain ⟨record, ran, each⟩ := held.held
    refine ⟨record, ran, fun x is => ?_⟩
    obtain ⟨⟨s'', ran', next⟩, refused⟩ := each x is
    refine ⟨⟨s'', ran', on next ⟨rfl, rfl⟩⟩, fun why holds => ?_⟩
    obtain ⟨k, hold, s₃, ran₃, next₃⟩ := refused why holds
    exact ⟨k, hold, s₃, ran₃, on next₃ ⟨rfl, rfl⟩⟩

private theorem answer_down {x : layer.Arrival PollIpUp fictionet_interface_packets.Taken}
    {ls : List (Told PollIpUp _ _)} {b : fictionet_interface_packets.ToIp (Slice U8)} :
    packetsDown (.below b :: answer x ++ ls.map Ev.lost : List PollIpEv) = [] ∧
      setsHostCalls (.below b :: answer x ++ ls.map Ev.lost : List PollIpEv) = [] := by
  have lost : setsHostCalls (ls.map Ev.lost : List PollIpEv) = [] := by induction ls <;> simp_all [setsHostCalls]
  have down : packetsDown (ls.map Ev.lost : List PollIpEv) = [] := by rw [packetsDown, downs_lost]; rfl
  cases x <;> exact ⟨down, lost⟩

include kept in
/-- **IP's laws since any point of its history are the laws of the IP with no packet of its
own**, and the owed messages the log sends stay the same. -/
theorem lawful_still {fills} (laws : ∀ l₀ h₀, Lawful ipT (StackIpLessons.ipApi (StackEffect.Tx.ipMem im)) bound back backUp (IpWith IpRules T Rel C l₀ h₀) sized sizedDown okT (fun _ _ => False)
      arrivalOk ready fills) (outside : WrapsOutside IpRules T Rel C sized okT)
      (refuses : RefusesOutside IpRules T Rel okT) (l₀ : List IpNativeRoutedEv) (h₀ : List PollIpEv) :
    Lawful (ipStill im) (StackIpLessons.ipApi (StackEffect.Tx.ipMem im)) bound back backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) sized sizedDown okT
      (fun _ _ => False) arrivalOk ready fills := by
  have start {s : StackDriven.IpState im} {l h} (rel : Rel s (l₀ ++ l) (h₀ ++ h)) (clock : C s) :
      IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s [] := ⟨.start rel, clock⟩
  have silent {s s' : StackDriven.IpState im} {l h} (here : IpOwedSent Rel out s (l₀ ++ l) (h₀ ++ h))
      (st : Stamped IpRules l₀ T (l₀ ++ l)) (next : IpWith IpRules T Rel C (l₀ ++ l) (h₀ ++ h) s' []) : IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀ s' h := by
    simpa only [List.append_nil] using IpWith.owedSent kept here st next ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s h now time b ok ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨a, s', ran, hands, went⟩ := (laws _ _).arrive now time b ok (start here.1 clock)
    refine ⟨a, s', ran, hands, went.imp ?_ ?_⟩
    · rintro ⟨ls, reached, held⟩
      refine ⟨ls, fun settled => ?_, fun is => ?_⟩
      · rw [List.append_assoc]
        exact IpWith.owedSent kept here st (by simpa only [List.nil_append] using reached settled) answer_down
      · rw [List.append_assoc]
        exact heldOwed kept here st answer_down (by simpa only [List.nil_append] using held is)
    · rintro ⟨is, reached⟩
      exact ⟨is, IpWith.owedSent kept here st reached ⟨rfl, rfl⟩⟩
  · rintro s h now time ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨x, s', ran, next⟩ := (laws _ _).pull now time (start here.1 clock)
    exact ⟨x, s', ran, IpWith.owedSent kept here st next (by cases x <;> exact ⟨rfl, rfl⟩)⟩
  · rintro s h now time q asked ⟨⟨l, here, st⟩, clock⟩
    obtain ⟨x, s', ran, next⟩ := (laws _ _).call now time q asked (start here.1 clock)
    refine ⟨x, s', ran, IpWith.owedSent kept here st next ?_⟩
    cases q <;> first | exact ⟨rfl, rfl⟩ | exact asked.elim
  · rintro s h rq ⟨⟨l, here, st⟩, clock⟩
    refine withArrivalEvidence_map ?_ ((laws _ _).header rq (start here.1 clock))
    rintro ⟨o, prepared, ran, next, again, now_, never⟩
    refine ⟨o, prepared, ran, silent here st next, again, fun hd is => ?_, fun why is now time =>
      IpWith.owedSent kept here st (never why is now time) ⟨rfl, rfl⟩⟩
    obtain ⟨len, least, wraps, refusals⟩ := now_ hd is
    refine ⟨len, least, fun now time room fits size => ?_, fun why selected => ?_⟩
    · obtain ⟨s', written, ran', length, body, sized, next'⟩ := wraps now time room fits size
      obtain ⟨es, rel, none_, since⟩ := outside here.1 clock time (is ▸ ran) fits size ran'
      exact ⟨s', written, ran', length, body, sized, IpWith.silent here st rel since next'.2
        ((IpLogShows.of_kept (kept here.1) (kept rel)).send none_)⟩
    · obtain ⟨g, answered, next'⟩ := refusals why selected
      refine ⟨g, answered, fun now time => ?_⟩
      obtain ⟨es, rel, none_, since⟩ := refuses selected here.1 time (is ▸ ran) answered
      exact IpWith.silent here st rel since next.2 none_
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
    (h₀ : List PollIpEv) : Answers (ipStill im) backUp (IpWith IpRules T (IpOwedSent Rel out) C l₀ h₀) okT arrivalOk := by
  refine ⟨?_, ?_⟩
  · rintro s h s' now time b x why ok ⟨⟨l, here, st⟩, clock⟩ ran holds
    obtain ⟨s'', ran', next⟩ := (laws (l₀ ++ l) (h₀ ++ h)).refused now time b x why ok (h := []) ⟨.start here.1, clock⟩ ran holds
    exact ⟨s'', ran', IpWith.owedSent kept here st next ⟨rfl, rfl⟩⟩
  · rintro s h s' now time x why ⟨⟨l, here, st⟩, clock⟩ ran holds
    obtain ⟨s'', ran', next⟩ := (laws (l₀ ++ l) (h₀ ++ h)).pulled now time x why (h := []) ⟨.start here.1, clock⟩ ran holds
    exact ⟨s'', ran', IpWith.owedSent kept here st next ⟨rfl, rfl⟩⟩

/-- IP's calls of a join that cross nothing. -/
theorem IpBoundaryWitness.still (w : IpBoundaryWitness im Rel) : IpBoundaryWitness im (IpOwedSent Rel out) where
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
