import LayerTcpAcceptance.SettleAnswers
import TcpLayer.Top.Join.Unheld
import TcpLayer.Top.Join.CallFree

/-! # After a settlement answered `true`, the names of its place are gone -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}


/-- Entries of which none answers a call on a settled name otherwise than "does not exist". -/
theorem SettledGone.append (gone : SettledGone l) (quiet : ∀ e ∈ es, e.cleared = none)
    (added : ∀ e, .base e ∈ es → ∀ nm ask answer, SettledBefore l (project l).length nm →
      .call nm ask ∈ e.above → .user nm answer ∈ e.up → answer = .refused .connectionDoesNotExist) :
    SettledGone (l ++ es) := by
  intro early e late split nm ask answer settled asked answered
  obtain ⟨more, rfl, rest⟩ | ⟨more, rfl, rest⟩ := List.append_eq_append_iff.mp split
  · rw [rest] at added quiet
    exact added e (by simp) nm ask answer
      (settledBefore_of_uncleared (fun x member => quiet x (by simp [member])) settled) asked answered
  · cases more with
    | nil =>
      rw [List.nil_append] at rest
      rw [List.append_nil] at gone added
      rw [← rest] at added
      exact added e (by simp) nm ask answer settled asked answered
    | cons first more =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact gone early e more rfl nm ask answer settled asked answered

/-- What the host's rows and its log keep besides the relation of the release theorem. -/
structure Gives (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop where
  unheld : Unheld mem s l
  gone : SettledGone l

/-- The relation of the release theorem, with them. -/
def GivesRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h ∧ Gives mem s l

theorem below_of_rel (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h) :
    GivenBelow s l := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  exact rows.1.gen_mono

theorem counted_of_rel (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  exact rows.1.count_ok.imp fun _ found => found.1

/-- What the events of a step took from above and made up is what crossed. -/
theorem crossed (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) :
    es.flatMap (tcpForm config key cookieKey deviceMtu).above = tookAbove tcpReadingWithSettle h xs ∧
      List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (tcpForm config key cookieKey deviceMtu).up) :=
  have step := rel.1.step rel'.1
  ⟨step.2.1, step.2.2.1⟩

/-- An entry that cleared a place is a settlement of it, answered `true`. -/
theorem asked_of_cleared {e : TcpSettleEv} {place : Nat} (cleared : e.cleared = some place) :
    .settle place ∈ (tcpForm config key cookieKey deviceMtu).above e ∧
      .settled true ∈ (tcpForm config key cookieKey deviceMtu).up e := by
  cases e with
  | settleClean _ | settleFlush _ _ _ => cases cleared; exact ⟨.head _, .head _⟩
  | _ => cases cleared

/-- No settled name is on the place 0 in the generation 0: that is no name of the log. -/
theorem settled_ne_zero (below : GivenBelow s l) {i nm : Nat} (settled : SettledBefore l i nm) : nm ≠ 0 := by
  rintro rfl
  have := (below 0#usize 0#u64 (by simpa [tcpNameId] using settled.named)).1
  exact absurd this (by decide)

/-- A step in which the program makes no call. A refusal from above reads as an ABORT on the name 0,
which no OPEN gives. -/
theorem GivesRel.of_quiet (given : GivesRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (rows : HoldersKept mem s s')
    (none_ : ∀ a ∈ tookAbove tcpReadingWithSettle h xs, a = .base (.call 0 .abort) ∨ a = .pullReport) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs) := by
  have above := (crossed given.1 rel').1
  have quiet : ∀ e ∈ es, e.cleared = none := fun e member => by
    cases place : e.cleared with
    | none => rfl
    | some _ =>
      have asked := List.mem_flatMap.mpr ⟨e, member, (asked_of_cleared (config := config) (key := key)
        (cookieKey := cookieKey) (deviceMtu := deviceMtu) place).1⟩
      rw [above] at asked
      rcases none_ _ asked with same | same <;> cases same
  refine ⟨rel', given.2.unheld.of_holders rows quiet, given.2.gone.append quiet ?_⟩
  intro e member nm ask answer settled asked _
  have crossed : TcpSettleAbove.base (.call nm ask) ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above :=
    List.mem_flatMap.mpr ⟨_, member, List.mem_map.mpr ⟨_, asked, rfl⟩⟩
  rw [above] at crossed
  rcases none_ _ crossed with same | same <;> cases same
  exact (settled_ne_zero (below_of_rel given.1) settled rfl).elim

theorem readAbove_call {us} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8} {nm : Nat} {ask : UserAsk}
    (read : tcpReading.above us (.call q) = .call nm ask) : ∃ who, calledName q.1 = some who ∧ nm = tcpNameId who := by
  obtain ⟨c, data⟩ := q
  cases c <;> first | (cases read; done) | (injection read with same; exact ⟨_, rfl, same.symm⟩)

/-- A host call. -/
theorem GivesRel.of_call (given : GivesRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {q x}
    (run : inPlaceCall mem s now q = ok (x, s'))
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))])) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) := by
  have counted := counted_of_rel given.1
  obtain ⟨above, up⟩ := crossed given.1 rel'
  have asks : ∀ a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above,
      a = .base (tcpReading.above [] (.call q)) := fun a member => by
    rw [above] at member; simpa [tookAbove, tcpReadingWithSettle] using member
  have quiet : ∀ e ∈ es, e.cleared = none := fun e member => by
    cases place : e.cleared with
    | none => rfl
    | some _ => cases asks _ (List.mem_flatMap.mpr ⟨e, member, (asked_of_cleared place).1⟩)
  refine ⟨rel', given.2.unheld.of_call (below_of_rel given.1) (callRows_in_place laws counted run) quiet,
    given.2.gone.append quiet ?_⟩
  intro e member nm ask answer settled asked answered
  obtain ⟨who, called, rfl⟩ := readAbove_call (TcpSettleAbove.base.inj
    (asks _ (List.mem_flatMap.mpr ⟨_, member, List.mem_map.mpr ⟨_, asked, rfl⟩⟩))).symm
  have refused := in_place_call_free laws counted (fun row slot owned => given.2.unheld _ row slot (by
    unfold slotRecordId; rw [owned.1]; exact settled)) called run
  -- The one answer made up is that refusal.
  obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
  obtain rfl := List.forall₂_nil_left_iff.mp rest
  have told : TcpSettleUp.base (.user (tcpNameId who) answer) ∈
      es.flatMap (tcpForm config key cookieKey deviceMtu).up :=
    List.mem_flatMap.mpr ⟨_, member, List.mem_map.mpr ⟨_, answered, rfl⟩⟩
  rw [same] at told
  obtain rfl := List.mem_singleton.mp told
  obtain ⟨answered, out⟩ := x
  obtain rfl : answered = _ := refused
  rcases reads with ⟨why, none_, -⟩ | ⟨_, err, matched, is⟩
  · cases why <;> cases none_
  · injection is with _ is
    rw [is]
    cases err <;> first | rfl | cases matched

/-- A settlement. -/
theorem GivesRel.of_settle (given : GivesRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem s at_ = ok (did, s'))
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))])) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))]) := by
  obtain ⟨above, up⟩ := crossed given.1 rel'
  have asks : ∀ a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above, a = .settle at_.val :=
    fun a member => by rw [above] at member; simpa [tookAbove, tcpReadingWithSettle] using member
  refine ⟨rel', given.2.unheld.of_settle laws (below_of_rel rel') (counted_of_rel given.1) run
    fun e member place cleared => ?_, ?_⟩
  · obtain ⟨asked, answered⟩ := asked_of_cleared (config := config) (key := key) (cookieKey := cookieKey)
      (deviceMtu := deviceMtu) cleared
    refine ⟨?_, TcpSettleAbove.settle.inj (asks _ (List.mem_flatMap.mpr ⟨e, member, asked⟩))⟩
    obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
    obtain rfl := List.forall₂_nil_left_iff.mp rest
    have told := List.mem_flatMap.mpr ⟨e, member, answered⟩
    rw [same] at told
    obtain rfl := List.mem_singleton.mp told
    exact reads
  · intro early e late split nm ask answer settled asked answered
    obtain ⟨more, rfl, rest⟩ | ⟨more, rfl, rest⟩ := List.append_eq_append_iff.mp split
    · cases asks _ (List.mem_flatMap.mpr ⟨.base e, by rw [rest]; simp, List.mem_map.mpr ⟨_, asked, rfl⟩⟩)
    · cases more with
      | nil =>
        cases asks _ (List.mem_flatMap.mpr ⟨.base e, by rw [List.nil_append] at rest; rw [← rest]; simp,
          List.mem_map.mpr ⟨_, asked, rfl⟩⟩)
      | cons first more =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj rest
        exact given.2.gone early e more rfl nm ask answer settled asked answered

end TcpLayerAcceptance
