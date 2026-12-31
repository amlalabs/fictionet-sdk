import LayerTcpAcceptance.SettleAnswers
import TcpLayer.Top.Join.CallFree
import TcpLayer.Top.Join.ListenEmpty
import TcpLayer.Top.Join.NamesSteps
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Join.ProjectCrossed
import TcpLayer.Top.Join.Seated
import TcpLayer.Top.Join.SeatsKept
import TcpLayer.Top.Join.Unheld

/-! # After a settlement answered `true`, the names of its place are gone -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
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

/-- An entry that gave a place memory cleared the place. -/
theorem cleared_of_fitted {e : TcpSettleEv} {slot : Nat} (some_ : e.fitted slot ≠ none) : e.cleared = some slot := by
  cases e with
  | settleClean | settleFlush => exact congrArg some (by_contra fun other => some_ (ite_eq_right other))
  | _ => exact (some_ rfl).elim

/-- The next connection of a place without a row gets no memory. -/
def VacantEmpty (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) : Prop :=
  ∀ at_ : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none →
    ¬ ((config.after l).places (tcpNameId ⟨at_, 0#u64⟩)).HasMemory

/-- Only a place with a row is given memory, and it keeps the row. -/
theorem VacantEmpty.step (laws : TcpStorageLaws mem) (empty : VacantEmpty mem config s l)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (kept : SeatsKept mem s s')
    (seated : ∀ e ∈ es, ∀ at_ : Usize, e.cleared = some at_.val → ∃ row, SlotSome mem s at_ row) :
    VacantEmpty mem config s' (l ++ es) := by
  intro at_ read
  obtain ⟨_ | row, _, before, -⟩ := laws.rows.1 s.rows at_
  · have same : (config.after (l ++ es)).places (tcpNameId ⟨at_, 0#u64⟩) =
        (config.after l).places (tcpNameId ⟨at_, 0#u64⟩) := placesAfter_append_quiet fun e member => by
      rw [tcpNameId_row]
      by_contra some_
      obtain ⟨_, _, _, _, seat⟩ := seated e member at_ (cleared_of_fitted some_)
      exact nomatch Library.ok_inj (before.symm.trans seat)
    rw [same]
    exact empty at_ before
  · obtain ⟨_, _, _, _, seat⟩ := kept.row at_ row (slotSome_of_read laws counted before)
    exact nomatch Library.ok_inj (read.symm.trans seat)

/-- What the host's rows and its log keep besides the relation of the release theorem. -/
structure Gives (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) : Prop where
  unheld : Unheld mem s l
  gone : SettledGone l
  seated : Seated mem s (project l)
  listens : ListensEmpty mem s
  vacant : VacantEmpty mem config s l

/-- The relation of the release theorem, with them. -/
def GivesRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h ∧ Gives mem config s l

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
    (∃ sizes, .settle place sizes ∈ (tcpForm config key cookieKey deviceMtu).above e) ∧
      .settled true ∈ (tcpForm config key cookieKey deviceMtu).up e := by
  cases e with
  | settleClean | settleFlush => cases cleared; exact ⟨⟨_, .head _⟩, .head _⟩
  | _ => cases cleared

/-- A step in which the program asks for no settlement clears no place. -/
theorem uncleared (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ place sizes, .settle place sizes ∉ tookAbove tcpReadingWithSettle h xs) : ∀ e ∈ es, e.cleared = none := by
  intro e member
  cases place : e.cleared with
  | none => rfl
  | some _ =>
    obtain ⟨⟨_, asked⟩, -⟩ := asked_of_cleared (config := config) (key := key) (cookieKey := cookieKey)
      (deviceMtu := deviceMtu) place
    exact (none_ _ _ ((crossed rel rel').1 ▸ List.mem_flatMap.mpr ⟨e, member, asked⟩)).elim

/-- A name is given to an OPEN that crossed, and with the answer that names it. -/
theorem opened_of_nameGiven {nm : Nat} (given : NameGiven (project es) nm) :
    (∃ a, .base a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above ∧ asksOpen a = true) ∧
      .base (.named nm) ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).up := by
  obtain ⟨a, asked, opens⟩ := asked_of_nameGiven given
  exact ⟨⟨a, base_above.mpr asked, opens⟩, base_up.mpr (named_of_nameGiven given)⟩

/-- The frame of `seated`: the places keep their rows and no OPEN crossed. -/
theorem Gives.seated_kept (given : Gives mem config s l) (kept : SeatsKept mem s s')
    (none_ : ∀ a, .base a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above → asksOpen a = false) :
    Seated mem s' (project (l ++ es)) := by
  rw [project_append]
  refine given.seated.step kept fun nm named => ?_
  obtain ⟨⟨a, asked, opens⟩, -⟩ := opened_of_nameGiven (config := config) (key := key) (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) named
  exact absurd ((none_ a asked).symm.trans opens) (by decide)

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
  have quiet := uncleared given.1 rel' fun _ _ asked => by rcases none_ _ asked with same | same <;> cases same
  have seated := given.2.seated_kept (es := es) (config := config) (key := key) (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) rows.seats fun a asked => by
      rw [above] at asked
      rcases none_ _ asked with same | same <;> cases same
      rfl
  refine ⟨rel', given.2.unheld.of_holders rows quiet, given.2.gone.append quiet ?_, seated,
    given.2.listens.of_holders rows, given.2.vacant.step laws (counted_of_rel given.1) rows.seats fun e member _ cleared =>
      nomatch (quiet e member).symm.trans cleared⟩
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

/-- A call of the application that leaves no settled name on a row and answers a settled name "does not
exist". -/
theorem GivesRel.of_answered (given : GivesRel mem laws config key cookieKey deviceMtu s l h) {q x}
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]))
    (unheld : (∀ e ∈ es, e.cleared = none) → Unheld mem s' (l ++ es))
    (kept : SeatsKept mem s s') (listens : ListensEmpty mem s')
    (opened : opensCall q.1 = true → ∀ who, x.1 = .Named who → ∃ row, SlotSome mem s' who.row row)
    (free : ∀ who, calledName q.1 = some who → Free mem s who → x.1 = .Refused .ConnectionDoesNotExist) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) := by
  obtain ⟨above, up⟩ := crossed given.1 rel'
  have asks : ∀ a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above,
      a = .base (tcpReading.above [] (.call q)) := fun a member => by
    rw [above] at member; simpa [tookAbove, tcpReadingWithSettle] using member
  have quiet := uncleared given.1 rel' fun _ _ asked => by cases asks _ (above ▸ asked)
  have seated : Seated mem s' (project (l ++ es)) := by
    rw [project_append]
    refine given.2.seated.step kept fun nm named => ?_
    obtain ⟨⟨a, asked, opens⟩, told⟩ := opened_of_nameGiven (config := config) (key := key)
      (cookieKey := cookieKey) (deviceMtu := deviceMtu) named
    obtain rfl := TcpSettleAbove.base.inj (asks _ asked)
    obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
    obtain rfl := List.forall₂_nil_left_iff.mp rest
    rw [same] at told
    obtain rfl := List.mem_singleton.mp told
    obtain ⟨who, out, answered, rfl⟩ : ∃ who out, x = (.Named who, out) ∧ nm = tcpNameId who := by
      obtain ⟨answer, out⟩ := x
      cases answer with
      | Named who => injection reads with is; exact ⟨who, out, rfl, is⟩
      | Taken | Received _ | Status _ => obtain ⟨_, is⟩ := reads; cases is
      | Refused _ => rcases reads with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> cases is
    obtain ⟨row, slot⟩ := opened (opens_of_ask (h := []) opens) who (congrArg Prod.fst answered)
    exact ⟨_, row, slot, (tcpNameId_row who).symm⟩
  refine ⟨rel', unheld quiet, given.2.gone.append quiet ?_, seated, listens,
    given.2.vacant.step laws (counted_of_rel given.1) kept fun e member _ cleared =>
      nomatch (quiet e member).symm.trans cleared⟩
  intro e member nm ask answer settled asked answered
  obtain ⟨who, called, rfl⟩ := readAbove_call (TcpSettleAbove.base.inj
    (asks _ (List.mem_flatMap.mpr ⟨_, member, List.mem_map.mpr ⟨_, asked, rfl⟩⟩))).symm
  have refused := free who called fun row slot owned => given.2.unheld _ row slot (by
    unfold slotRecordId; rw [owned.1]; exact settled)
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

/-- A host call. -/
theorem GivesRel.of_call (given : GivesRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {q x}
    (run : inPlaceCall mem s now q = ok (x, s'))
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))])) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) :=
  have counted := counted_of_rel given.1
  have rows := callRows_in_place laws counted run
  given.of_answered rel' (given.2.unheld.of_call (below_of_rel given.1) rows) rows.seats
    (given.2.listens.of_call rows) (fun opens _ is => (is ▸ rows).named opens)
    fun _ called free => in_place_call_free laws counted free called run

/-- A settlement. -/
theorem GivesRel.of_settle (given : GivesRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize} {did : Bool}
    {sizes : Option RowPlaces} (run : settleWith mem memoryOf s at_ sizes = ok (did, s'))
    (rel' : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inr (.inl (at_, sizes)))), .up (.answer (.inr (.inl did)))])) :
    GivesRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inr (.inl (at_, sizes)))), .up (.answer (.inr (.inl did)))]) := by
  have counted := counted_of_rel given.1
  obtain ⟨above, up⟩ := crossed given.1 rel'
  have asks : ∀ a ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above, a = .settle at_.val sizes :=
    fun a member => by rw [above] at member; simpa [tookAbove, tcpReadingWithSettle] using member
  have told : ∀ e ∈ es, ∀ place, e.cleared = some place → did = true ∧ place = at_.val := fun e member place cleared => by
    obtain ⟨⟨_, asked⟩, answered⟩ := asked_of_cleared (config := config) (key := key) (cookieKey := cookieKey)
      (deviceMtu := deviceMtu) cleared
    refine ⟨?_, (TcpSettleAbove.settle.inj (asks _ (List.mem_flatMap.mpr ⟨e, member, asked⟩))).1⟩
    obtain ⟨u, us, reads, rest, same⟩ := List.forall₂_cons_left_iff.mp up
    obtain rfl := List.forall₂_nil_left_iff.mp rest
    have told := List.mem_flatMap.mpr ⟨e, member, answered⟩
    rw [same] at told
    obtain rfl := List.mem_singleton.mp told
    exact reads
  have seats := settle_seats laws run
  refine ⟨rel', given.2.unheld.of_settle laws (below_of_rel rel') counted run told, ?_,
    given.2.seated_kept (config := config) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) seats
      (fun a asked => nomatch asks _ asked), given.2.listens.of_settle laws counted run,
    given.2.vacant.step laws counted seats fun e member i cleared => ?_⟩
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
  · obtain ⟨yes, here⟩ := told e member _ cleared
    obtain rfl := UScalar.eq_of_val_eq here
    rcases settle_rows laws counted run with ⟨no, -⟩ | ⟨-, -, row, read, -⟩
    · exact nomatch no.symm.trans yes
    · exact ⟨row, slotSome_of_read laws counted read⟩

end TcpLayerAcceptance
