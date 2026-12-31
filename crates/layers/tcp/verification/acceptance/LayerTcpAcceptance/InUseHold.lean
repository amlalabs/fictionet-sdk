import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.GivenUpRow
import LayerTcpAcceptance.ReadsTags
import LayerTcpAcceptance.PlaceMemory
import LayerTcpAcceptance.SettleAnswer
import TcpLayer.Effect.Tcp.InUse

/-! # `Tcp::in_use` answers as `InUseOk` says -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A row is not in use: it is CLOSED, owes no reset, and a RECEIVE on it says that the connection does not
exist. -/
def RowIdle (row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.state = .Closed ∧ row.reset = .None ∧ SaysGone row

/-- The replies and the resets the log owes are those of the ring and of the rows. -/
private theorem owes_nothing_iff {hBase : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s (project l) hBase) :
    (∃ owed, owedState (project l) = some owed ∧ (owed.replies ≠ [] ∨ owed.aborts ≠ [])) ↔
      s.owed_len ≠ 0#usize ∨ ∃ i row, SlotSome mem s i row ∧ row.reset ≠ .None := by
  obtain ⟨owed, state, count, -, -, forth, back⟩ := rel.host_queue.owed_match
  have length : s.owed_len = 0#usize ↔ owed.replies = [] := by
    rw [← List.length_eq_zero_iff, count]
    exact ⟨fun is => by rw [is]; rfl, fun is => UScalar.eq_of_val_eq (is.trans rfl)⟩
  constructor
  · rintro ⟨_, state', some_⟩
    obtain rfl := Option.some.inj (state.symm.trans state')
    refine some_.imp length.not.mpr fun some_ => ?_
    obtain ⟨⟨nm, entry⟩, member⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨i, row, _, _, _, _, _, _, _, slot, -, owes, -⟩ := forth nm entry member
    exact ⟨i, row, slot, by rw [owes]; exact nofun⟩
  · refine fun some_ => ⟨owed, state, some_.imp length.not.mp ?_⟩
    rintro ⟨i, row, slot, owes⟩
    cases reset : row.reset with
    | None => exact (owes reset).elim
    | Owed ends seqNo tos hop tsP tsV tsE =>
      obtain ⟨entry, member, -⟩ := back i row _ _ _ _ _ _ _ slot reset
      exact List.ne_nil_of_mem member

/-- "Not in use" is answered exactly when the ring is empty and no row is in use. -/
private theorem in_use_false_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    stream.Tcp.in_use mem s = ok false ↔
      s.owed_len = 0#usize ∧ ∀ i row, SlotSome mem s i row → RowIdle row := by
  obtain ⟨count, counted⟩ := counted_of_rel rel
  rw [TcpEffect.Tcp.in_use_false_iff mem laws.rows counted]
  refine and_congr_right fun _ => ⟨fun all i row slot => ?_, fun all i row inside read => ?_⟩
  · obtain ⟨n, counted', inside, read⟩ := slot
    obtain rfl := Library.ok_inj (counted.symm.trans counted')
    exact (TcpEffect.Conn.in_use_false_iff _ _ _ _ row).mp (all i row inside read)
  · exact (TcpEffect.Conn.in_use_false_iff _ _ _ _ row).mpr (all i row ⟨count, counted, inside, read⟩)

/-- What every reading of the log says of a name the application holds, whose row is CLOSED. -/
private theorem held_says (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (held : NameHeld l (slotRecordId i row)) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) (closed : row.incarnation.state = .Closed) :
    ∃ last, lastLog (cs (slotRecordId i row)) = some last ∧
      (ReceiveAnswer last.agreed (entries last.log) 1 (.Refused .ConnectionDoesNotExist) .closed ↔ SaysGone row) := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, own, rows, -⟩ := base.witness
  exact ended_says own rows base.opened reads slot closed numbered owned
    (mem_names_of_nameGiven held.1) held.2.1

/-- What `Tcp::in_use` says, in every reading of the log. -/
theorem in_use_says (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (free : Unheld mem s l)
    {said : Bool} (run : stream.Tcp.in_use mem s = ok said) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) : InUseOk cs l said := by
  obtain ⟨-, _, base, named, -⟩ := id rel
  have owes := owes_nothing_iff (l := l) base.toRel
  have opened {place : Nat} := placeOpen_iff (l := l) base.toRel reads (place := place)
  have idle := in_use_false_rows rel
  constructor
  · intro used
    by_contra no
    rw [Bool.eq_false_iff.mpr no] at run
    obtain ⟨empty, all⟩ := idle.mp run
    rcases used with owed | ⟨place, open_⟩ | ⟨nm, last, held, isLast, more⟩
    · rcases owes.mp owed with some_ | ⟨i, row, slot, reset⟩
      · exact some_ empty
      · exact reset (all i row slot).2.1
    · obtain ⟨i, row, slot, -, live⟩ := opened.mp open_
      exact live (all i row slot).1
    · obtain ⟨i, row, slot, rfl, numbered, owned⟩ := row_of_nameHeld rel held
      obtain ⟨closed, -, gone⟩ := all i row slot
      obtain ⟨_, isLast', says_⟩ := held_says rel reads slot held numbered owned closed
      obtain rfl := Option.some.inj (isLast.symm.trans isLast')
      exact more (says_.mpr gone)
  · intro yes
    by_contra neither
    obtain ⟨unused, unreleased⟩ := not_or.mp neither
    obtain ⟨noneOwed, noneOpen, noneHeld⟩ := not_or.mp unused |>.imp_right not_or.mp
    obtain ⟨empty, noReset⟩ := not_or.mp (owes.not.mp noneOwed)
    subst yes
    refine nomatch Library.ok_inj (run.symm.trans (idle.mpr ⟨not_not.mp empty, fun i row slot => ?_⟩))
    have closed : row.incarnation.state = .Closed := not_not.mp fun live =>
      noneOpen ⟨i.val, opened.mpr ⟨i, row, slot, rfl, live⟩⟩
    refine ⟨closed, not_not.mp fun reset => noReset ⟨i, row, slot, reset⟩, ?_⟩
    by_cases numbered : row.generation = 0#u64
    · obtain ⟨_, _, rows, -⟩ := base.witness
      have fresh := (rows.2.ends i row slot).fresh closed numbered
      exact ⟨fresh.1, fresh.2.1, .inl fresh.2.2⟩
    cases owned : row.orphaned with
    | true =>
      exact (unreleased ⟨_, named.numbered i row slot numbered,
        ((named.rows i row slot).released.1 owned).releasedIn, free i row slot⟩).elim
    | false =>
      rcases nameHeld_of_row rel free slot numbered owned with held | ⟨-, gone⟩
      · obtain ⟨last, isLast, says_⟩ := held_says rel reads slot held numbered owned closed
        by_contra left
        exact noneHeld ⟨_, last, held, isLast, fun answer => left (says_.mp answer)⟩
      · obtain ⟨-, len, fin, ended⟩ := row_of_given_up rel slot numbered owned gone
        exact ⟨len, fin, .inl ended⟩

/-- The clause of `ReadsOk` on `in_use`. -/
theorem GivesOf.inUse {c : TcpInit M Bf Rn Rw Ow} (given : GivesOf mem laws c s l h) :
    ∃ said, stream.Tcp.in_use mem s = ok said ∧ ∀ cs, Reads mem c l cs → InUseOk cs l said := by
  obtain ⟨count, counted⟩ := counted_of_rel given.1
  obtain ⟨said, run⟩ := TcpEffect.Tcp.in_use_answers mem laws.rows counted
  exact ⟨said, run, fun _ reads => in_use_says given.1 given.2.unheld run reads.tags⟩

end TcpLayerAcceptance
