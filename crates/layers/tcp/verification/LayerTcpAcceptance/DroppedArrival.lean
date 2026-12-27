import LayerTcpAcceptance.Top

/-! # Examples: a layer that drops every arrival, in any form

`dropsArrivals mem` is TCP's layer with one change: an arrival is answered `Done` and nothing else
happens. `finished_after_drop` runs it on the host with no connection: an arrival, then `prepare`,
which has nothing to send. Whatever the form it meets, the form then allows a log whose one input
from below is that arrival, with nothing handed up or down, and calls that log finished. The checks
of TCP's release theorems refute the changed layer with this and the reset the RFC owes
(`closed_ack_not_finished`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- TCP's layer, but an arrival is dropped without a word. -/
def dropsArrivals {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) :
    fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit :=
  { tcpTakes mem with arrive := fun self _ _ => ok (.Done, self) }

private theorem latest_at_zero {E B U W D : Type} {r : Rfc E B U W D} {l : List E}
    (timed : r.At 0 l) : r.latest l = 0 := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have first : (r.time e).getD 0 = 0 := by
      cases at_ : r.time e with
      | none => rfl
      | some t => rw [timed e List.mem_cons_self t at_]; rfl
    rw [Rfc.latest, first, ih fun x member => timed x (List.mem_cons_of_mem _ member)]
    rfl

/-- What an arrival gives, when what the form asks to know of its record is known. -/
private theorem arrival_taken {evidence : Option (Bl → Prop)} {b : Bl} {P : Prop}
    (taken : withArrivalEvidence evidence b P) (given : ∀ known, evidence = some known → known b) :
    P := by
  cases evidence with
  | none => exact taken
  | some known => exact taken (given known rfl)

theorem finished_after_drop {E B U W D Q A : Type}
    {api : Api (Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed)) Q A}
    {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl Nr) (Told Ab A Nr) (Asked fictionet_core.layer.NoUnit Ur Q)
      (Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {evidence : Option (Bl → Prop)}
    {Rel : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) → List E →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr) → Prop}
    (meets : MeetsRfc (dropsArrivals topMem) api r rd bound back backUp Rel
      (arrivalEvidence := evidence))
    (start : Rel topHost [] []) (fresh : r.Recoverable [] 0) (b : Bl)
    (given : ∀ known, evidence = some known → known b) :
    ∃ l, r.At 0 l ∧ r.Finished l ∧ Kept r rd l [.below b] := by
  have quiet : (dropsArrivals topMem).LayerInst.prepare topHost 0#u64 = ok (none, topHost) :=
    topHost_prepare_none
  have released : (dropsArrivals topMem).LayerInst.unblocked topHost = ok topHost :=
    topHost_unblocked
  have clock_zero {l : List E} (timed : r.At 0 l) : r.clock l 0#u64 = 0 := by
    rw [Rfc.clock, latest_at_zero timed]; rfl
  have none_at : r.At 0 ([] : List E) := fun _ member => by cases member
  -- The arrival: the changed layer answers `Done` and keeps its state.
  obtain ⟨a₁, s₁, arrived, -, taken⟩ := arrival_taken (meets.arrive 0#u64 b start) given
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj arrived)
  rcases taken with ⟨es₁, after₁, timed₁, deadline₁, -, -⟩ | ⟨-, owes, -⟩
  swap
  · rcases owes with ⟨hd, s', sends⟩ | ⟨s', unblocked, hd, s'', sends⟩
    · rw [quiet] at sends; cases (Prod.mk.inj (Library.ok_inj sends)).1
    · obtain rfl := Library.ok_inj (released.symm.trans unblocked)
      rw [quiet] at sends; cases (Prod.mk.inj (Library.ok_inj sends)).1
  have after₁ := after₁ (by intro same; cases same)
  rw [clock_zero none_at] at timed₁ deadline₁
  have still₁ : r.Recoverable es₁ 0 := deadline₁ fresh
  -- `prepare`: nothing to send and no wake, so the log is finished.
  obtain ⟨o, s₂, es₂, prepared, after₂, timed₂, -, silent⟩ := meets.prepare 0#u64 after₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (quiet.symm.trans prepared))
  obtain ⟨deadline₂, rest⟩ := silent rfl
  rw [List.nil_append, clock_zero timed₁] at timed₂ deadline₂
  have timed : r.At 0 (es₁ ++ es₂) := fun e member =>
    (List.mem_append.mp member).elim (timed₁ e) (timed₂ e)
  have still₂ : r.Recoverable (es₁ ++ es₂) (r.latest (es₁ ++ es₂)) := by
    rw [latest_at_zero timed]
    exact Rfc.Recoverable.mono (deadline₂ still₁) (by omega)
  refine ⟨es₁ ++ es₂, timed, ?_, meets.kept after₂⟩
  exact (rest ⟨topHost, topHost_pull_nothing⟩).2 seq.FAR topHost_wake_far
    (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) still₂

end TcpLayerAcceptance
