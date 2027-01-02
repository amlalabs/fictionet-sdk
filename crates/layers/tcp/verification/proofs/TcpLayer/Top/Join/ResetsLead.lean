import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Lemmas.SendsNoText
import TcpLayer.Top.Calls.HandshakesKnown
import TcpLayer.Top.Join.OpeningWaits
import TcpLayer.Top.Join.ResolutionHost.CallRows

/-! # A SYN leaves with no reset of an ABORT owed for its pair

`ResetsLead`: it holds of every SYN of a connection in the log, and no connection has the pair of a row that owes a reset
(`PairsFree`), so it will hold of the next. What was owed when the connection opened is marked in the queue
(`OpeningWaits`). A row comes to owe a reset only as it closes, for its own pair, and no other
row has that pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h h' : List LayerEv}

/-- The SYNs in the log left with no reset of an ABORT owed for their pairs, and so will the next. -/
structure ResetsLead (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) : Prop where
  free : PairsFree mem s
  syns : EachAt SynLeads log
  waits : OpeningWaits mem s log
  known : TcpTop.HandshakesKnown mem s log

/-- No two connections have one pair. -/
abbrev PairsOnce (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i j r1 r2, i ≠ j → SlotSome mem s i r1 → SlotSome mem s j r2 → HasFourTuple r1.state → HasFourTuple r2.state →
    r1.ends ≠ r2.ends

/-- Every connection is the one that was, and a row that comes to owe a reset owes its own. -/
abbrev PairsKept (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ old row => TcpEffect.PairKept (fun _ => False) (TcpEffect.pairOf row) (TcpEffect.pairOf old)

theorem _root_.TcpLayerTopRowsInvPlus.TcpTopInvPlus.pairsOnce (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    PairsOnce mem s := by
  obtain ⟨_, -, rows, -⟩ := H.witness
  exact rows.1.unique_tcb

theorem RowsRel.pairs (kept : RowsKept mem s next) : PairsKept mem s next := kept.mono fun _ _ _ => (·.pair)

/-- Two rows of a step, where the place `i` may open a connection for a pair of `opens i`. -/
private theorem apart {opens : Usize → conn.Ends → Prop} (free : PairsFree mem s) (once : PairsOnce mem s)
    (one : ∀ {i j ends}, opens i ends → opens j ends → i = j)
    (new : ∀ {i ends}, opens i ends → ∀ {j old}, SlotSome mem s j old → TcpEffect.resetEnds old.reset ≠ some ends ∧
      (HasFourTuple old.state → old.ends = ends → j = i ∨ ∀ row, SlotSome mem next j row → row.state = .Closed ∧
          row.reset = old.reset))
    {i j : Usize} {row old owing was : conn.Conn Bf Rn} (slot : SlotSome mem next i row) (before : SlotSome mem s i old)
    (slot' : SlotSome mem next j owing) (before' : SlotSome mem s j was) (four : HasFourTuple row.state)
    (kept : TcpEffect.PairKept (opens i) (TcpEffect.pairOf row) (TcpEffect.pairOf old))
    (kept' : TcpEffect.PairKept (opens j) (TcpEffect.pairOf owing) (TcpEffect.pairOf was)) :
    TcpEffect.resetEnds owing.reset ≠ some row.ends := by
  intro owes
  have other (closed : owing.state = .Closed) : j ≠ i := fun is => by
    rw [SlotSome.unique slot (is ▸ slot'), closed] at four
    exact four
  rcases kept.live ((paired_iff _).mpr four) with ⟨live, same⟩ | opened <;>
    rcases kept'.owes _ owes with owed | ⟨closed, ⟨live', same'⟩ | opened'⟩
  · exact free before ((paired_iff _).mp live) before' owed same.symm
  · exact once i j _ _ (other closed).symm before before' ((paired_iff _).mp live) ((paired_iff _).mp live') (same.symm.trans same')
  · refine ((new opened' before).2 ((paired_iff _).mp live) same.symm).elim (fun is => other closed is.symm) fun gone => ?_
    rw [(gone _ slot).1] at four
    exact four
  · exact (new opened before').1 owed
  · refine ((new opened before').2 ((paired_iff _).mp live') same'.symm).elim (other closed) fun gone => ?_
    exact (new opened before').1 ((gone _ slot').2 ▸ owes)
  · exact other closed (one opened' opened)

/-- A step where one place opens a connection for a pair. No row owes a reset for that pair, and a connection that has it is at
that place, or closes. -/
theorem _root_.TcpLayerTopRowsInvPlus.PairsFree.of_opens {opens : Usize → conn.Ends → Prop} (free : PairsFree mem s)
    (once : PairsOnce mem s) (one : ∀ {i j ends}, opens i ends → opens j ends → i = j)
    (new : ∀ {i ends}, opens i ends → ∀ {j old}, SlotSome mem s j old → TcpEffect.resetEnds old.reset ≠ some ends ∧
      (HasFourTuple old.state → old.ends = ends → j = i ∨ ∀ row, SlotSome mem next j row → row.state = .Closed ∧
          row.reset = old.reset))
    (back : ∀ i row, SlotSome mem next i row → ∃ old, SlotSome mem s i old ∧
      TcpEffect.PairKept (opens i) (TcpEffect.pairOf row) (TcpEffect.pairOf old)) :
    PairsFree mem next := by
  intro _ _ _ _ _ slot four slot' owes same
  obtain ⟨_, before, kept⟩ := back _ _ slot
  obtain ⟨_, before', kept'⟩ := back _ _ slot'
  exact apart (opens := opens) free once one new slot before slot' before' four kept kept' (same ▸ owes)

/-- The connections of a step that opens none are those that were. -/
theorem PairsOnce.of_rows (once : PairsOnce mem s) (rows : PairsKept mem s next) :
    PairsOnce mem next := fun i j r1 r2 other slot slot' four four' same => by
  obtain ⟨old, before, kept⟩ := rows.back i r1 slot
  obtain ⟨old', before', kept'⟩ := rows.back j r2 slot'
  obtain ⟨live, ends⟩ := (kept.live ((paired_iff _).mpr four)).resolve_right id
  obtain ⟨live', ends'⟩ := (kept'.live ((paired_iff _).mpr four')).resolve_right id
  exact once i j old old' other before before' ((paired_iff _).mp live) ((paired_iff _).mp live')
    (ends.symm.trans (same.trans ends'))

/-- A step that opens no connection. -/
theorem _root_.TcpLayerTopRowsInvPlus.PairsFree.of_rows (free : PairsFree mem s) (once : PairsOnce mem s)
    (rows : PairsKept mem s next) : PairsFree mem next :=
  free.of_opens (opens := fun _ _ => False) once False.elim False.elim rows.back

/-- A host call: an OPEN takes a place once no row owes a reset for its pair. -/
theorem _root_.TcpLayerTopRowsInvPlus.PairsFree.of_callRows (free : PairsFree mem s) (once : PairsOnce mem s) {call answer}
    (step : CallRows mem s next call answer) : PairsFree mem next := by
  cases step with
  | kept rows => exact free.of_rows once (rows.mono fun _ _ _ => (·.1.pair))
  | @opened at_ _ made _ _ others slot _ _ _ none_ alone =>
    intro i j row owing ends there four there' owes
    by_cases here : i = at_
    · subst here
      obtain rfl := SlotSome.unique there slot
      exact fun is => alone four there' (is ▸ owes)
    by_cases here' : j = at_
    · subst here'
      obtain rfl := SlotSome.unique there' slot
      cases none_.symm.trans owes
    obtain ⟨_, before, kept⟩ := others.back _ _ here there
    obtain ⟨_, before', kept'⟩ := others.back _ _ here' there'
    exact fun same => apart (opens := fun _ _ => False) free once False.elim False.elim there before there' before' four kept.pair
      kept'.pair (same ▸ owes)
  | @released who _ _ _ _ others prior _ slot holder =>
    refine free.of_opens (opens := fun _ _ => False) once False.elim False.elim fun i row there => ?_
    by_cases here : i = who.row
    · subst here
      obtain rfl := SlotSome.unique there slot
      exact ⟨_, prior, holder.2.pair⟩
    · exact (others.back i row here there).imp fun _ => .imp_right (·.pair)

/-- Before the first call no row owes a reset. -/
theorem ResetsLead.start (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] h) : ResetsLead mem s [] := by
  refine ⟨fun _ _ _ owing _ _ _ slot owes => ?_, .nil, .start initial, .start initial⟩
  obtain ⟨_, state, -, -, -, -, logged⟩ := initial.host_queue.owed_match
  cases Option.some.inj state
  cases reset : owing.reset with
  | Owed => exact nomatch (logged _ _ _ _ _ _ _ _ _ slot reset).choose_spec.1
  | _ => rw [reset] at owes; cases owes

/-- A step that logs nothing and opens no connection. -/
theorem ResetsLead.of_same_log (before : ResetsLead mem s log)
    (first : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next log h)
    (rows : RowsKept mem s next) (stays : TcpEffect.QueueStays mem s next)
    (settled : TcpTop.SettledKept mem s next) : ResetsLead mem next log := by
  obtain ⟨_, -, inv, -⟩ := first.witness
  exact ⟨before.free.of_rows inv.1.unique_tcb rows.pairs, before.syns, before.waits.of_same_log first stays rows.connections,
    before.known.of_same_log first after settled⟩

/-- What a step sends after `log`, by a host where no connection has the pair of a row that owes a reset. -/
theorem ResetsLead.sends (before : ResetsLead mem s log) (kept : SegmentKept mem s config key cookieKey deviceMtu log es)
    (free : PairsFree mem next) (waits : OpeningWaits mem next (log ++ es))
    (known : TcpTop.HandshakesKnown mem next (log ++ es)) : ResetsLead mem next (log ++ es) :=
  ⟨free, before.syns.append (kept.syns before.free), waits, known⟩

/-- A step that hands nothing down. -/
theorem ResetsLead.silent (before : ResetsLead mem s log) (first : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) h') (free : PairsFree mem next)
    (waits : OpeningWaits mem next (log ++ es)) (known : TcpTop.HandshakesKnown mem next (log ++ es))
    (silent : downs h' = downs h) : ResetsLead mem next (log ++ es) := by
  obtain ⟨_, reads, -⟩ := after.witness
  exact ⟨free, before.syns.append (.of_noSyn (noSyn_of_down reads (nothing_down first after silent))), waits, known⟩

end TcpLayerTopJoin
