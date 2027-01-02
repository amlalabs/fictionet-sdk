import TcpLayer.Top.Join.ListenersTaken
import TcpLayer.Top.Join.ConnectionsStay

/-! # A connection that stays through a segment keeps the number of its SYN

A segment opens the connection of a row for a pair of `opens`, or the row keeps its connection, with the number of our SYN and the
time since when it waits for an ACK (`SynStays`). A row in SYN-RECEIVED was ticked first, so its timer does not take it back to
LISTEN under a SYN. A segment that asks for no connection opens none but that of a cookie. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpRowKept TcpLayerListener

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {key : Array U8 32#usize} {micros now : U64}
  {opens : conn.Ends → Prop}

/-- The connection of `row`, if it has one, is one that the step opens. -/
private def Opened {B E : Type} (opens : conn.Ends → Prop) (row : conn.Conn B E) : Prop :=
  HasFourTuple row.incarnation.state → opens row.incarnation.ends

private theorem Opened.then {B E : Type} {old row : conn.Conn B E} (opened : Opened opens old) (same : SameHolder old row opens) :
    Opened opens row := fun four =>
  (same.pair.live ((paired_iff _).mpr four)).elim (fun ⟨was, ends⟩ =>
    (congrArg opens (show row.incarnation.ends = _ from ends)).mpr (opened ((paired_iff _).mp was))) id

/-- Before the segment comes to its row. Where it `asks` for a connection, no row took one yet. -/
private def Ready {B E : Type} (asks : Prop) (opens : conn.Ends → Prop) (old row : conn.Conn B E) : Prop :=
  SameHolder old row opens ∧ (Settled old → (asks → old.incarnation.state = .SynReceived → Paced old) →
    Settled row ∧ (asks → row.incarnation.state = .SynReceived → Paced row) ∧ (Stays default row old ∨ Opened opens row))

/-- `row` holds the connection of `old`, with its SYN, or one that the step opens. Where the segment `asks` for a connection, the
time since when `old` waits for an ACK is one that a call showed. -/
def SynStays {B E : Type} (asks : Prop) (opens : conn.Ends → Prop) (old row : conn.Conn B E) : Prop :=
  SameHolder old row opens ∧ (Settled old → (asks → old.incarnation.state = .SynReceived → Paced old) →
    Settled row ∧ (Stays default row old ∨ (HasFourTuple row.incarnation.state → opens row.incarnation.ends)))

/-- A segment that asks for a connection confirms no cookie, and one that asks for none opens none by itself. -/
theorem synStays_steps (laws : TcpStorageLaws mem) (asks : Prop) (at_ : Usize) (opens : conn.Ends → Prop) :
    SegmentSteps mem asks key micros now (· = at_) opens (fun _ => Ready asks opens) (fun _ => SynStays asks opens)
      (TcpEffect.AsksToOpen ·.flags → asks) where
  refl _ row := ⟨.refl row, fun settled paced => ⟨settled, paced, .inl .refl⟩⟩
  trans first second := ⟨first.1.trans second.1, fun settled paced => by
    obtain ⟨settled, paced, kept⟩ := first.2 settled paced
    obtain ⟨settled, paced, kept'⟩ := second.2 settled paced
    refine ⟨settled, paced, ?_⟩
    rcases kept with stays | opened
    · exact kept'.imp_left (·.trans stays)
    · exact .inr (opened.then second.1)⟩
  weaken ready := ready.imp_right fun kept settled paced => (kept settled paced).imp_right And.right
  after first second := ⟨first.1.trans second.1, fun settled paced => by
    obtain ⟨settled, paced, kept⟩ := first.2 settled paced
    obtain ⟨settled, kept'⟩ := second.2 settled paced
    refine ⟨settled, ?_⟩
    rcases kept with stays | opened
    · exact kept'.imp_left (·.trans stays)
    · exact .inr (opened.then second.1)⟩
  seated plain _ same listens taken numbered := ⟨same, fun _ _ =>
    ⟨fun _ => ⟨(nomatch taken.symm.trans ·), fun _ => numbered⟩, (absurd · plain),
      .inr (Opened.then (fun four => by rw [listens] at four; exact four.elim) same)⟩⟩
  ended {_ _ next} same closed _ := ⟨same.mono fun _ => False.elim, fun _ _ => by
    have over : ¬ Opening next := fun opening => opening.elim (nomatch closed.symm.trans ·) (nomatch closed.symm.trans ·)
    exact ⟨.of_rest fun _ => over, fun _ taken => (nomatch closed.symm.trans taken), .inl (.of_rest fun _ => over)⟩⟩
  segment _ asked same ticked run settle := ⟨same, fun settled paced =>
    (settled_of_segment (bufLaw laws) settled (fun asks taken => ⟨paced (asked asks) taken, ticked (asked asks) taken⟩) run
      settle).imp_right (.imp_right fun ⟨listens, _⟩ =>
        Opened.then (fun four => by rw [listens] at four; exact four.elim) same)⟩

end TcpLayerTopJoin
