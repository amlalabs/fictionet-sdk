import TcpLayer.Top.Calls.DialClock
import TcpLayer.Top.Calls.NamesBelow
import TcpLayer.Top.Calls.OpenPassive

/-! # What a call that takes no SYN keeps of the connections of listeners

A listener's connection that is being opened after such a call was so before, in the same row, with the same name and the
same number (`ListenersKept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {l : List TcpSettleEv} {h : List LayerEvSettle} {old row : conn.Conn Bf Rn}

/-- A listener's connection that is being opened was so before, with the same name and the same number. -/
def ConnectionKept (old row : conn.Conn Bf Rn) : Prop :=
  Settled old → Settled row ∧ (row.incarnation.opened = .Passive → Opening row →
    Opening old ∧ numberReads row = numberReads old ∧ row.generation = old.generation)

/-- The calls that take no SYN. -/
abbrev Untaking : Scope := ⟨0, True, True, False⟩

/-- No listener took a SYN from `s` to `s'`. -/
structure ListenersKept (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  micros : s'.micros = s.micros
  rows : ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧ ConnectionKept old row

private theorem ConnectionKept.of_number {seat : Seat} (number : NumberKept seat row old) (takes : ¬ seat.takes)
    (named : row.incarnation.opened = .Passive → Opening row → row.generation = old.generation) : ConnectionKept old row :=
  fun settled => (number.settled.resolve_left takes settled).imp_right fun stays passive opens =>
    let ⟨same, lasts⟩ := stays passive opens
    ⟨lasts.opening opens, same, named passive opens⟩

theorem ConnectionKept.trans {mid : conn.Conn Bf Rn} (first : ConnectionKept old mid) (second : ConnectionKept mid row) :
    ConnectionKept old row := fun settled =>
  let ⟨settled, early⟩ := first settled
  (second settled).imp_right fun late passive opens =>
    let ⟨opens, same, named⟩ := late passive opens
    let ⟨opens, same₀, named₀⟩ := early ((congrArg (·.2.2.2.2) same).symm.trans passive) opens
    ⟨opens, same.trans same₀, named.trans named₀⟩

theorem ListenersKept.refl (s : Tcp M Bf Rn Rw Ow) : ListenersKept mem s s :=
  ⟨rfl, fun _ row slot => ⟨row, slot, fun settled => ⟨settled, fun _ opens => ⟨opens, rfl, rfl⟩⟩⟩⟩

theorem ListenersKept.trans {mid : Tcp M Bf Rn Rw Ow} (first : ListenersKept mem s mid) (second : ListenersKept mem mid s') :
    ListenersKept mem s s' :=
  ⟨second.micros.trans first.micros, fun i row slot =>
    let ⟨mid, between, late⟩ := second.rows i row slot
    let ⟨old, prior, early⟩ := first.rows i mid between
    ⟨old, prior, early.trans late⟩⟩

/-- A call that keeps the names of the rows. -/
theorem ListenersKept.of_numbers (numbers : NumbersKept mem Untaking s s') (held : HoldersKept mem s s') : ListenersKept mem s s' := by
  refine ⟨numbers.choice.micros, fun i row slot => ?_⟩
  obtain ⟨old, prior, named⟩ := held.back i row slot
  obtain ⟨_, read, number⟩ := numbers.rows i row slot.choose_spec.2.2
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans prior.choose_spec.2.2))
  exact ⟨_, prior, .of_number number id fun _ _ => named.generation⟩

/-- The setting that offers ECN leaves the microseconds. -/
private theorem offer_micros {slot : TcpName} {now : U64} {answer}
    (run : Tcp.host_call mem s now (.Set slot (.Ecn true)) = ok (answer, s')) : s'.micros = s.micros := by
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair, TcpLayerStepClock.stepped_eq] at run
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl
  | some =>
    iterate 2 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl
    iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl

/-- The connection of a new name is a dial, or in LISTEN. -/
private theorem not_opening (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {call} {data : Slice U8} {nm : TcpName}
    {out : List U8} (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now (.inl (call, data)) = ok (.inl (.Named nm, out), s'))
    (slot : SlotSome mem s' nm.row row) (same : row.generation = nm.generation) (passive : row.incarnation.opened = .Passive) :
    ¬ Opening row := by
  have opens := named_opens run
  obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases call <;> try (cases opens; done)
  all_goals
    obtain ⟨⟨_, _⟩, host, run⟩ := Library.bind_ok_inv made
    cases Library.ok_inj run
  · intro opening
    have := (DialClock.of_open rel host row slot same (by rintro closed; rcases opening with is | is <;> cases is.symm.trans closed)).1
    cases this.symm.trans passive
  · obtain ⟨here, _, read, -, -, listens⟩ := open_passive_listens laws host
    obtain rfl := Option.some.inj (Library.ok_inj ((here ▸ read).symm.trans slot.choose_spec.2.2))
    rintro (is | is) <;> cases is.symm.trans listens

/-- **A call of the application** takes no SYN. -/
theorem ListenersKept.of_call (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {q : TcpSettleCall}
    {a : TcpSettleAnswer} (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s')) : ListenersKept mem s s' := by
  have number : s'.micros = s.micros ∧ ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧
      ∃ seat : Seat, ¬ seat.takes ∧ NumberKept seat row old := by
    by_cases offers : ∃ call, q = .inl call ∧ OffersEcn call.1
    · obtain ⟨⟨_, _⟩, rfl, _, rfl⟩ := offers
      obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact ⟨offer_micros host, fun i row slot => ((offer_numbers laws host).back i row slot).imp fun _ => .imp_right (⟨_, id, ·⟩)⟩
    · have ⟨_, _, inv, _⟩ := rel
      have ⟨choice, rows⟩ := settle_call_rows (scope := Untaking) inv run (fun call is offer => offers ⟨call, is, offer⟩)
        fun _ _ _ => trivial
      exact ⟨choice.micros, fun i row slot => (rows i row slot).imp fun _ => .imp_right fun kept => ⟨_, id, kept.2⟩⟩
  refine ⟨number.1, fun i row slot => ?_⟩
  obtain ⟨old, prior, _, takes, number⟩ := number.2 i row slot
  refine ⟨old, prior, .of_number number takes fun passive opens => ?_⟩
  have named {old'} (prior' : SlotSome mem s i old') (held : HeldAs old' row) : row.generation = old.generation :=
    SlotSome.unique prior' prior ▸ held.generation
  have counted := rows_counted rel
  match q with
  | .inl _ =>
    have asked := run
    obtain ⟨⟨⟨_, _⟩, _⟩, made, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    cases callRows_in_place laws counted made with
    | kept rows => obtain ⟨_, prior', held⟩ := rows.holders.back i row slot; exact named prior' held
    | @opened at_ next _ answered _ others opened holder =>
      by_cases here : i = at_
      · subst here
        obtain rfl := SlotSome.unique slot opened
        obtain rfl := answered
        exact (not_opening rel asked slot (UScalar.eq_of_val_eq (congrArg (·.1) holder)) passive opens).elim
      · obtain ⟨_, prior', held⟩ := others.back i row here slot; exact named prior' held.toHeldAs
    | @released who _ _ _ _ others was _ left holder =>
      by_cases here : i = who.row
      · subst here
        obtain rfl := SlotSome.unique slot left
        obtain rfl := SlotSome.unique prior was
        exact UScalar.eq_of_val_eq holder.2.generation
      · obtain ⟨_, prior', held⟩ := others.back i row here slot; exact named prior' held.toHeldAs
  | .inr (.inl (at_, _)) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    rcases settle_rows laws counted made with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
    · exact named slot (.refl row)
    rotate_left
    · obtain ⟨_, prior', held⟩ := step.kept.holders.back i row slot; exact named prior' held
    by_cases here : i = at_
    · rcases opens with is | is <;> cases is.symm.trans (cleared.closed row (here ▸ slot))
    · obtain ⟨_, prior', held⟩ := cleared.others.back i row here slot; exact named prior' held.toHeldAs
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, made, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, prior', held⟩ := ((RowsKept.refl s).of_pull laws made).holders.back i row slot
    exact named prior' held

end TcpTop
