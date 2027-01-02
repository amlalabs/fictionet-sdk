import TcpLayer.Lemmas.ReceiveGives.Answer
import TcpLayer.Top.Calls.LastUntilHeard
import TcpLayer.Top.Calls.SynMadeDown

/-! # A call that hands nothing down

What it adds to a record is a `QuietCall` (`quietCall_of_inv`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}

/-- Every event is of the time `t`, but that a row's closing reaches the user. -/
def TimedAt (t : Nat) (made : List (CallsEv Msg)) : Prop :=
  ∀ e ∈ made, (∃ time nm, e = .flushAbort time nm) ∨ ∀ time, e.time = some time → time = t

/-- The events of a record that a call at `t` adds are of that time. Of a reset that TCP owes the form asks no time. -/
private theorem time_of_event {nm : Nat} {c : CallsEv Msg} (owes : c.OwesReset) {x : Tagged Msg}
    (inside : x ∈ subLog nm (toHostLog [c])) {e : Entry Msg} (is : e ∈ entries [x.ev])
    (unsent : ∀ tx more, x.ev ≠ .entry (.sent tx more)) :
    c.time = some e.time := by
  cases c with
  | host he =>
    cases he with
    | conn n y =>
      obtain ⟨-, rfl⟩ : n = nm ∧ x = y := by simpa [toHostLog, subLog] using inside
      obtain ⟨_, _, v⟩ := x
      cases v <;> simp_all [entries, CallsEv.time, HostEv.time, Ev.time, Entry.time]
    | _ => simp [toHostLog, subLog] at inside
  | release _ _ mark | pathLimited _ _ _ _ _ _ mark | unsentSeg _ _ _ _ _ mark =>
    cases mark <;> simp only [toHostLog, subLog] at inside <;> split at inside <;> simp_all [subLog, CallsEv.time] <;>
      grind [entries, Entry.time, Event.time]
  | _ =>
    simp only [toHostLog, subLog] at inside
    first
      | cases inside
      | (split at inside <;> simp_all [CallsEv.time]
         all_goals grind [entries, Entry.time, Event.time, CallsEv.OwesReset])

/-- What a call at `t` adds to a record has the time `t`, but a reset that TCP owes. -/
theorem times_of_call {made : List (CallsEv Msg)} {nm t : Nat} (owes : OwedResets made) (at_ : TimedAt t made) :
    ∀ v ∈ (subLog nm (toHostLog made)).map Tagged.ev, (∀ tx more, v ≠ .entry (.sent tx more)) →
      ∀ e ∈ entries [v], e.time = t := fun v there unsent e of_ => by
  obtain ⟨x, logged, rfl⟩ := List.mem_map.mp there
  obtain ⟨c, member, here⟩ := mem_subLog_hostLog logged
  rcases at_ c member with ⟨_, _, rfl⟩ | at_
  · cases here
  · exact at_ _ (time_of_event (owes c member) here of_ unsent)

theorem ResetsWait.append {a b : List (Ev Msg)} (first : ResetsWait a) (last : ResetsWait b) : ResetsWait (a ++ b) := by
  intro early tx more late split
  rcases List.append_eq_append_iff.mp split with ⟨mid, rfl, rest⟩ | ⟨mid, is, rest⟩
  · obtain ⟨front, e, rfl, plain, was⟩ := last mid tx more late rest
    exact ⟨a ++ front, e, by simp, plain, was⟩
  · cases mid with
    | nil =>
      obtain ⟨front, e, none_, -⟩ := last [] tx more late (by simpa using rest.symm)
      simp at none_
    | cons v mid =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      obtain ⟨front, e, rfl, plain, was⟩ := first early tx more mid is
      exact ⟨front, e, rfl, plain, was.imp_right fun ⟨t, rest, is⟩ => ⟨t, rest ++ b, by rw [is]; rfl⟩⟩

private theorem ResetsWait.of_none {a : List (Ev Msg)} (none_ : ∀ tx more, .entry (.sent tx more) ∉ a) : ResetsWait a :=
  fun _ tx more _ split => (none_ tx more (by rw [split]; simp)).elim

private theorem ResetsWait.behind {e : Entry Msg} {tx : Tx} {more : SendMore} {b : List (Ev Msg)}
    (plain : ∀ tx more, e ≠ .sent tx more)
    (was : (∃ r m, e = .received r m) ∨ ∃ t, b = [.entry (.wire (.closed t .abort))])
        (none_ : ∀ tx more, .entry (.sent tx more) ∉ b) :
    ResetsWait (.entry e :: .entry (.sent tx more) :: b) := by
  intro early tx' more' late split
  match early with
  | [] => exact (plain tx' more' (Ev.entry.inj (List.cons.inj split).1)).elim
  | [_] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at split
    obtain ⟨rfl, -, rfl⟩ := split
    exact ⟨[], e, rfl, plain, was.imp_right fun ⟨t, is⟩ => ⟨t, [], is⟩⟩
  | _ :: _ :: _ => exact (none_ tx' more' (by rw [(List.cons.inj (List.cons.inj split).2).2]; simp)).elim

/-- One event of the log that hands nothing down. -/
private theorem resets_wait_one {nm : Nat} {c : CallsEv Msg} (quiet : c.down = [])
    (named : ∀ x, .conn nm x ∈ toHostLog [c] → ∀ tx more, x.ev = .entry (.sent tx more) → ∃ pair, x.pair = some pair) :
    ResetsWait ((subLog nm (toHostLog [c])).map Tagged.ev) := by
  cases c with
  | connRstOwe _ n _ x =>
    by_cases here : n = nm <;> simp only [toHostLog, subLog, here, ite_true, ite_false, List.map_cons, List.map_nil]
    · exact .behind (by simp) (.inl ⟨_, _, rfl⟩) (by simp)
    · exact .of_none (by simp)
  | abortOwe _ n | keepAliveAbortOwe _ n =>
    by_cases here : n = nm <;> simp only [toHostLog, subLog, here, ite_true, ite_false, List.map_cons, List.map_nil]
    · exact .behind (by simp) (.inr ⟨_, rfl⟩) (by simp)
    · exact .of_none (by simp)
  | host e =>
    refine .of_none fun tx more there => ?_
    obtain ⟨⟨_, _, _⟩, inside, rfl⟩ := List.mem_map.mp there
    obtain ⟨pair, rfl⟩ := named _ (mem_of_mem_subLog inside) tx more rfl
    obtain rfl := List.mem_singleton.mp (mem_of_mem_subLog inside)
    cases quiet
  | unsentSeg | pathLimited => cases quiet
  | release _ _ starts => refine .of_none ?_; cases starts <;> simp only [toHostLog, subLog] <;> split <;> simp [subLog]
  | _ => refine .of_none ?_; simp only [toHostLog, subLog]; try split
         all_goals simp

/-- What a step that hands nothing down adds to a record. -/
theorem quietCall_of_inv {before made : List (CallsEv Msg)} {past : List LayerEv}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s (before ++ made) past) (down : ∀ e ∈ made, e.down = [])
    {nm t : Nat} (heard : (subLog nm (toHostLog made)).countP (Heard ·.ev) ≤ 1)
    (at_ : TimedAt t made) : QuietCall t (subLog nm (toHostLog made)) := by
  obtain ⟨_, reads, -⟩ := inv.witness
  have times := times_of_call (nm := nm) (List.forall_mem_append.mp inv.clock_inv.log_owes.resets).2 at_
  have sent : ResetsWait ((subLog nm (toHostLog made)).map Tagged.ev) := by
    have named (x : Tagged Msg) (there : .conn nm x ∈ toHostLog made) tx more
        (is : x.ev = .entry (.sent tx more)) : ∃ pair, x.pair = some pair := by
      obtain ⟨pair, _, ends, -⟩ := sent_between reads (by rw [toHostLog_append]; exact List.mem_append_right _ there) is
      exact ⟨pair, ends⟩
    clear * - down named
    induction made with
    | nil => intro early _ _ _ split; simp [toHostLog, subLog] at split
    | cons c rest ih =>
      rw [← List.singleton_append, toHostLog_append] at named ⊢
      rw [TcpLayerTopRecoverable.subLog_append, List.map_append]
      exact (resets_wait_one (down c (.head _)) fun x there => named x (List.mem_append_left _ there)).append
        (ih (fun e there => down e (.tail _ there)) fun x there => named x (List.mem_append_right _ there))
  refine ⟨times, fun e there => ?_, List.countP_map .. ▸ heard, fun tx more there => ?_, sent⟩
  · obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp there
    by_cases ours : ∃ tx more, v = .entry (.sent tx more)
    · obtain ⟨tx, more, rfl⟩ := ours
      obtain rfl : e = _ := List.mem_singleton.mp of_
      obtain ⟨_, of_record, -⟩ := List.mem_map.mp inside
      obtain ⟨early, late, split⟩ := List.append_of_mem inside
      obtain ⟨front, u, rfl, plain, -⟩ := sent early tx more late split
      have sorted := (reads.1 nm (mem_names_of_conn_mem
          (by rw [toHostLog_append]; exact List.mem_append_right _ (mem_of_mem_subLog of_record)))).2.2.2.2.2.2.1
      rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.map_append, split] at sorted
      have sorted := (List.pairwise_append.mp (List.pairwise_append.mp sorted).2.1).2.2 (.entry u) (by simp) _ (.head _) _ _ rfl rfl
      exact times (.entry u) (by simp [split]) (by simpa using plain) u (.head _) ▸ sorted
    · exact (times v inside (fun tx more is => ours ⟨tx, more, is⟩) e of_).ge
  · obtain ⟨x, inside, is⟩ := List.mem_map.mp there
    exact no_syn_of_no_down inv down (mem_of_mem_subLog inside) is

end TcpTop
