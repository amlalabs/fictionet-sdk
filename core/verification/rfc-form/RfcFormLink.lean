import RfcRefines
import LinkHostRules

/-! # `rfc/link` read as core's `Rfc`, and a worked instance

`Link.form` reads the station rules of `rfc/link` as it is: a relation per
event over the station's ARP translation table (`Rfc.ofSteps`). Below are
frames, up is what the link hands IP (`StackBoundary.IpInput`), above is IP's
send of an IPv4 datagram to a next hop (`StackBoundary.Frame`), and down is the octets of a frame
sent.

* A frame that carries no ARP packet goes to IP as `Eth.HandsUp` says: a
  frame the station's MAC does not recognize (IEEE 802.3 clause 4.2.4.1.1,
  `Eth.Recognition`) goes nowhere.
* A frame that carries an ARP packet is processed as `Arp.Receives` says,
  and a reply goes out as `Arp.EthReplyEncodes` says; one whose packet does
  not decode is discarded.
* IP's send of an IPv4 datagram is a frame or an ARP request, as
  `Eth.SendsIpv4` says over the current table.

`Link.receive` is the receive rule alone, `Eth.HandsUp` per frame for a
station's recognition (`Rfc.ofRule`). `Link.handsUp` is an engine spec for
it: it takes every frame, queues what `Eth.HandsUp` sends IP, and hands it
up. It refines
`Link.receive` (`handsUp_refines`). The engine spec that does nothing does
not (`nothing_not_receive`), though it meets the allowed half
(`nothing_receive_allowed`). -/

open Machines Aeneas.Std

namespace Link

open Link.Eth

/-! ## The station rules -/

/-- What happens at the link's sides. -/
inductive Ev where
  /-- A frame that carries no ARP packet, and what goes to IP. -/
  | ip (f : Frame) (out : Option (StackBoundary.IpInput Bytes))
  /-- A frame that carries an ARP packet, the optional checks the station
  used, and the reply it sends with its Ethernet request and octets. -/
  | arp (f : Frame) (p : Arp.Packet) (chk : Arp.OptionalChecks)
      (reply : Option (Arp.Reply × Request × Bytes))
  /-- A frame whose ARP packet does not decode. -/
  | arpBad (f : Frame) (e : Arp.Error)
  /-- IP's send of an IPv4 datagram to a next hop (the shared
  `StackBoundary.Frame` record), and what the link does. -/
  | send (f : StackBoundary.Frame) (out : Ipv4Sent)

/-- The octets the link sends for an outcome of IP's send. -/
def Eth.Ipv4Sent.wire : Ipv4Sent → Bytes
  | .frame w => w
  | .request w => w

/-- One event, over the translation table, by the rules of `rfc/link`. -/
def Step (st : Arp.Station) (rec : Recognition) (tbl : Arp.Table) : Ev → Arp.Table → Prop
  | .ip f out, tbl' => Arp.ofFrame f = none ∧ HandsUp rec f out ∧ tbl' = tbl
  | .arp f p chk reply, tbl' => Arp.ofFrame f = some (.ok p) ∧
      Arp.receive st chk tbl p = (tbl', reply.map (·.1)) ∧
      ∀ rp r w, reply = some (rp, r, w) → Arp.EthReplyEncodes st chk tbl tbl' p rp r w
  | .arpBad f e, tbl' => Arp.ofFrame f = some (.error e) ∧ tbl' = tbl
  | .send f out, tbl' => SendsIpv4 st tbl f out ∧ tbl' = tbl

/-- The station rules of `rfc/link` as core reads an RFC spec, for station
`st`, whose MAC recognizes as `rec` says, starting with the table `tbl₀`. -/
def form (st : Arp.Station) (rec : Recognition) (tbl₀ : Arp.Table) :
    Rfc Ev Frame (StackBoundary.IpInput Bytes) StackBoundary.Frame Bytes :=
  Rfc.ofSteps (fun tbl => tbl = tbl₀) (Step st rec) (fun _ => True)
    (fun | .ip f _ | .arp f _ _ _ | .arpBad f _ => [f] | .send .. => [])
    (fun | .send f _ => [f] | _ => [])
    (fun | .ip _ out => out.toList | _ => [])
    (fun | .arp _ _ _ reply => (reply.map (·.2.2)).toList | .send _ out => [out.wire] | _ => [])
    (fun _ => none)

/-! ## The receive rule alone -/

/-- A frame and what goes to IP. -/
abbrev Received := Frame × Option (StackBoundary.IpInput Bytes)

/-- `Eth.HandsUp`, per frame, at a station whose MAC recognizes as `rec`
says. -/
def receive (rec : Recognition) : Rfc Received Frame (StackBoundary.IpInput Bytes) Empty Empty :=
  Rfc.ofRule (fun e => HandsUp rec e.1 e.2) (fun e => [e.1]) (fun _ => []) (fun e => e.2.toList)
    (fun _ => []) (fun _ => none)

/-- What the engine sends IP for a frame its MAC recognizes: an RFC 894
frame of type 0800 as IPv4 and one of type 86DD as IPv6, and an RFC 1042
packet holding an IPv4 datagram as IPv4. -/
def handUpClient (f : Frame) : Option (StackBoundary.IpInput Bytes) :=
  match f.payload with
  | .typed etherType data =>
    if etherType = etherTypeIPv4 then some (.ipv4 data (cast f.dst))
    else if etherType = etherTypeIPv6 then some (.ipv6 data (isGroup f.dst))
    else none
  | .llc llc =>
    match snapClient llc with
    | some (etherType, data) =>
      if etherType = etherTypeIPv4 then some (.ipv4 data (cast f.dst)) else none
    | none => none

/-- What the engine sends IP for a frame: nothing for one its MAC does
not recognize. -/
def handUp (rec : Recognition) (f : Frame) : Option (StackBoundary.IpInput Bytes) :=
  if rec.Recognizes f.dst then handUpClient f else none

theorem handUpClient_allowed (f : Frame) : HandsUpClient f (handUpClient f) := by
  unfold HandsUpClient handUpClient
  cases f.payload with
  | typed etherType data =>
    dsimp only
    split <;> [rfl; split <;> rfl]
  | llc llc =>
    dsimp only
    cases snapClient llc with
    | none => rfl
    | some c =>
      obtain ⟨etherType, data⟩ := c
      dsimp only
      split <;> simp

theorem handUp_allowed (rec : Recognition) (f : Frame) : HandsUp rec f (handUp rec f) := by
  unfold HandsUp handUp
  by_cases h : rec.Recognizes f.dst
  · simp only [h, ↓reduceIte]
    exact handUpClient_allowed f
  · simp only [h, ↓reduceIte]

/-- The engine's state: what it queued for IP, the frames it took and what
it gave, and the RFC events it did. -/
structure HandsUpState where
  queue : List (StackBoundary.IpInput Bytes)
  took : List Frame
  gave : List (StackBoundary.IpInput Bytes)
  log : List Received

/-- The outlet up: the head of the queue. -/
def upOutlet : Outlet HandsUpState (StackBoundary.IpInput Bytes) where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.queue.length
  give a o a' := match o with
    | some x => a.queue = x :: a'.queue ∧ a'.took = a.took ∧ a'.gave = a.gave ++ [x] ∧
        a'.log = a.log
    | none => a.queue = [] ∧ a' = a
  holds a := a.queue ≠ []
  some_lt := by
    rintro a a' x ⟨q, -, -, -⟩
    show a'.queue.length < a.queue.length
    rw [q]
    simp
  some_holds := by
    rintro a a' x ⟨q, -, -, -⟩
    rw [q]
    simp
  none_same := by
    rintro a a' ⟨q, rfl⟩
    exact ⟨fun h => h q, rfl⟩

/-- An outlet that never gives. -/
def emptyOutlet (A : Type) : Outlet A Empty where
  K := Unit
  rank := ⟨fun _ _ => False, ⟨fun x => ⟨x, fun _ h => h.elim⟩⟩, fun h _ => h.elim⟩
  measure _ := ()
  give a o a' := o = none ∧ a' = a
  holds _ := False
  some_lt h := nomatch h.1
  some_holds h := nomatch h.1
  none_same h := ⟨id, h.2⟩

/-- The receive path as an engine spec. A step takes any frames, logs each
with `handUp`'s answer and queues that answer for IP. Nothing comes from
above and nothing goes down. -/
def handsUp (rec : Recognition) :
    Spec HandsUpState Frame (StackBoundary.IpInput Bytes) Empty Empty where
  init a := a = ⟨[], [], [], []⟩
  Inv a := (∀ e ∈ a.log, e.2 = handUp rec e.1) ∧ a.took = a.log.map (·.1) ∧
    a.gave ++ a.queue = a.log.flatMap (·.2.toList)
  takeBelow a _ xs did a' := a' = ⟨a.queue ++ xs.filterMap (handUp rec), a.took ++ xs, a.gave,
    a.log ++ xs.map (fun f => (f, handUp rec f))⟩ ∧ did = decide (xs ≠ [])
  takeAbove a _ ws did a' := ws = [] ∧ did = false ∧ a' = a
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake _ := none
  spent _ := False
  up := upOutlet
  down := emptyOutlet _
  trace a := ⟨a.took, a.gave, [], []⟩
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

theorem flatMap_handUp (rec : Recognition) (xs : List Frame) :
    (xs.map (fun f => (f, handUp rec f))).flatMap (fun e : Received => e.2.toList) =
      xs.filterMap (handUp rec) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons]
    rw [ih]
    cases handUp rec x <;> rfl

theorem handsUp_laws (rec : Recognition) : (handsUp rec).Laws where
  init_trace h := by subst h; rfl
  takeBelow h := by obtain ⟨rfl, -⟩ := h; rfl
  takeAbove h := by obtain ⟨rfl, -, rfl⟩ := h; rfl
  giveUp {a o a'} h := by
    cases o with
    | none => obtain ⟨-, rfl⟩ := h; simp [handsUp]
    | some x =>
      obtain ⟨-, t, g, -⟩ := h
      show (⟨a'.took, a'.gave, [], []⟩ : Trace _ _ _ _) = ⟨a.took, a.gave ++ [x], [], []⟩
      rw [t, g]
  giveDown h := by obtain ⟨rfl, rfl⟩ := h; simp [handsUp]
  inv_init h := by subst h; exact ⟨fun _ he => (by cases he), rfl, rfl⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨k, t, g⟩ ⟨rfl, -⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact k e he
      · obtain ⟨f, -, rfl⟩ := List.mem_map.1 he
        rfl
    · show a.took ++ xs = (a.log ++ xs.map (fun f => (f, handUp rec f))).map (·.1)
      simp [t, Function.comp_def]
    · show a.gave ++ (a.queue ++ xs.filterMap (handUp rec)) =
        (a.log ++ xs.map (fun f => (f, handUp rec f))).flatMap (·.2.toList)
      rw [← List.append_assoc, g, List.flatMap_append, flatMap_handUp rec]
  inv_takeAbove := by
    rintro a now ws did a' inv ⟨-, -, rfl⟩
    exact inv
  inv_giveUp := by
    rintro a o a' ⟨k, t, g⟩ h
    cases o with
    | none => obtain ⟨-, rfl⟩ := h; exact ⟨k, t, g⟩
    | some x =>
      obtain ⟨q, t', g', l'⟩ := h
      refine ⟨by rw [l']; exact k, by rw [t', l', t], ?_⟩
      rw [g', l', ← g, q]
      simp
  inv_giveDown := by
    rintro a o a' inv ⟨-, rfl⟩
    exact inv
  guarantees _ := ⟨trivial, trivial⟩

/-- The worked instance: the receive engine spec refines `Eth.HandsUp`. -/
theorem handsUp_refines (rec : Recognition) :
    (handsUp rec).RefinesRfc (receive rec)
      (Reading.id Frame (StackBoundary.IpInput Bytes) Empty Empty)
      (·.log) (fun _ => ()) ((handsUp rec).pulled _) where
  allowedBy :=
    { init := by
        intro a h
        subst h
        exact ⟨rfl, rfl⟩
      allowed := by
        rintro a ⟨k, -, -⟩ e he
        rw [k e he]
        exact handUp_allowed rec e.1
      below := by
        rintro a now xs did a' - ⟨rfl, -⟩
        refine ⟨xs.map (fun f => (f, handUp rec f)), rfl, ?_, ?_, ?_, rfl⟩
        · show (xs.map (fun f => (f, handUp rec f))).flatMap (fun e => [e.1]) = xs.map (fun x => x)
          rw [List.map_id']
          induction xs with
          | nil => rfl
          | cons x xs ih => simp only [List.map_cons, List.flatMap_cons]; rw [ih]; rfl
        · simp [receive, Rfc.ofRule]
        · intro e _ t h
          cases h
      above := by
        rintro a now ws did a' - ⟨rfl, -, rfl⟩
        exact ⟨[], by simp, rfl, rfl, fun _ he => (by cases he), (List.append_nil _).symm⟩
      giveUp := by
        rintro a o a' - h
        cases o with
        | none => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, (List.append_nil _).symm⟩
        | some x =>
          refine ⟨h.2.2.2, ?_⟩
          show a'.gave.map _ = a.gave.map _ ++ _
          rw [h.2.2.1, List.map_append]
          rfl
      giveDown := by
        rintro a o a' - ⟨-, rfl⟩
        exact ⟨rfl, rfl⟩
      given := by
        rintro a ⟨k, -, g⟩
        refine Rfc.Gave.id_iff.mpr (Rfc.Shows.inOrder ?_ ⟨a.queue, g⟩ List.nil_prefix)
        intro e he
        show HandsUp rec e.1 e.2
        rw [k e he]
        exact handUp_allowed rec e.1 }
  requiredBy :=
    { onTimeBelow := fun _ _ _ => Rfc.Recoverable.of_finished trivial _
      onTimeAbove := fun _ _ _ => Rfc.Recoverable.of_finished trivial _
      holdsUp := by
        rintro a ⟨-, -, g⟩
        rw [Spec.pulled, List.length_map]
        show a.queue ≠ [] ↔ a.gave.length < (a.log.flatMap (·.2.toList)).length
        rw [← g, List.length_append, Nat.lt_add_right_iff_pos, List.length_pos_iff]
      holdsDown := by
        intro a _
        have nil : ∀ l : List Received, l.flatMap (fun _ => ([] : List Empty)) = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons _ _ ih => simp
        show False ↔ ([] : List Empty).length < ((receive rec).madeDown a.log).length
        simp only [Rfc.madeDown, receive, Rfc.ofRule, nil, List.length_nil, Nat.lt_irrefl]
      roomBelow := fun _ no => absurd trivial no
      roomAbove := fun _ no => absurd trivial no
      takesBelow := by
        intro a now x _ _
        exact ⟨[], true, _, rfl, rfl⟩
      takesAbove := fun _ w _ _ => nomatch w
      quiet := fun _ _ _ _ _ => trivial
      wakes := fun _ _ late => absurd (Rfc.Recoverable.of_finished trivial _) late }

/-! ## Doing nothing -/

/-- A frame, so an input can be offered. -/
instance : Nonempty Frame :=
  ⟨⟨Vector.replicate 6 0, Vector.replicate 6 0, none, .typed etherTypeIPv4 []⟩⟩

/-- The receive rule's items, read as themselves. -/
abbrev receiveRead := Reading.id Frame (StackBoundary.IpInput Bytes) Empty Empty

/-- The engine spec that does nothing meets the allowed half of the receive
rule. -/
theorem nothing_receive_allowed (rec : Recognition) (rb ra : Prop) (w : Option U64) (sp : Prop) :
    (Spec.nothing Frame (StackBoundary.IpInput Bytes) Empty Empty rb ra w sp).AllowedBy
      (receive rec) receiveRead (fun _ => []) (fun _ => ()) (fun _ => []) :=
  Spec.nothing_allowed _ _ _ _ rb ra w sp (receive rec) receiveRead (fun _ => ())
    (fun _ he => (by cases he))

/-- The engine spec that does nothing does not refine the receive rule,
whatever its log and whatever it says it handed up. -/
theorem nothing_not_receive (rec : Recognition) (rb ra : Prop) (w : Option U64) (sp : Prop)
    (log : Unit → List Received) (handed : Unit → List (Option (StackBoundary.IpInput Bytes))) :
    ¬ (Spec.nothing Frame (StackBoundary.IpInput Bytes) Empty Empty rb ra w sp).RefinesRfc
      (receive rec) receiveRead log (fun _ => ()) handed :=
  Spec.nothing_fails _ _ _ _ rb ra w sp (receive rec) receiveRead log (fun _ => ()) handed

#print axioms handsUp_refines
#print axioms nothing_not_receive

end Link
