import UdpLayer.Effect.Prepare
import UdpLayer.Effect.Refuse
import UdpLayer.Lemmas.Sim.NextSend
import UdpLayer.Top.NextLeft
import UdpLayer.Top.QueuedAt

/-! # The row `pull` and `prepare` choose

Both begin with the choice of the row whose turn it is to send (`UdpSelectRun`). It changes how many datagrams of each
socket wait for the layer below, and the fields that say whose turn it is. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem

/-- Row `i` is as it was, except for how many of its datagrams wait for the layer below. -/
def UdpRowKept (mem : memory.Memory X M P R AD) (rows rows' : R) (i : Usize) : Prop :=
  (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
  ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
    ∃ d, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some { sock with waiting := d })

/-- Only the rows and the sender selection fields may differ. -/
def UdpPullFrame (u u' : Udp X M P R AD) : Prop :=
  u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }

theorem UdpRowKept.refl (mem : memory.Memory X M P R AD) (rows : R) (i : Usize) :
    UdpRowKept mem rows rows i :=
  ⟨id, fun sock h => ⟨sock.waiting, h⟩⟩

theorem UdpPullFrame.trans {a b c : Udp X M P R AD} (h1 : UdpPullFrame a b) (h2 : UdpPullFrame b c) :
    UdpPullFrame a c := by
  unfold UdpPullFrame at *
  rw [h2, h1]

/-- The sender selection of `Udp.pull` at `now`: the state it leaves and the row it chose. -/
structure UdpSelectRun (mem : memory.Memory X M P R AD) (n : Usize) (s : Udp X M P R AD) (now : U64)
    (s1 : Udp X M P R AD) (r : Option Usize) : Prop where
  turn : NextTurn mem s now r s1
  frame : UdpPullFrame s s1
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n
  rows : ∀ i, i.val < n.val → UdpRowKept mem s.rows s1.rows i
  /-- The row chosen holds a datagram that does not wait. -/
  chosen : ∀ i, r = some i → QueuedAt mem s1.rows n i

private theorem NextTurn.frame {mem : memory.Memory X M P R AD} {s s1 : Udp X M P R AD} {now : U64}
    {r : Option Usize} (turn : NextTurn mem s now r s1) : UdpPullFrame s s1 := by
  obtain ⟨_, _, rfl, _⟩ := retry_at_writes turn.retried; rfl

theorem udp_select_of_turn {mem : memory.Memory X M P R AD} (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s1 : Udp X M P R AD} {n : Usize} {now : U64} {r : Option Usize} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (turn : NextTurn mem s now r s1) : UdpSelectRun mem n s now s1 r := by
  obtain ⟨_, retried, left_, _⟩ := retry_at_spec laws count now
  obtain rfl := Library.ok_inj (retried.symm.trans turn.retried)
  have rewaits := left_.rewaits laws
  have count' := rewaits.count.trans count
  obtain ⟨_, found, queued⟩ := next_sender_spec mem _ n count' fun i =>
    let ⟨o, _, acc⟩ := laws.law.agree _ i; ⟨o, acc.row⟩
  obtain rfl := Library.ok_inj (found.symm.trans turn.next)
  refine ⟨turn, (NextTurn.frame turn), count', fun i inside => ?_, fun i chosen => by subst chosen; exact queued⟩
  rcases rewaits.row i inside with ⟨none_, none'⟩ | ⟨old, new, was, is_, same_⟩
  · exact ⟨fun _ => none', fun sock h => nomatch Library.ok_inj (none_.symm.trans h)⟩
  · refine ⟨fun h => (nomatch Library.ok_inj (was.symm.trans h)), fun sock h => ⟨new.waiting, ?_⟩⟩
    obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans h))
    rw [is_]; exact congrArg (ok ∘ some) same_

/-- The choice at one clock has one outcome. -/
theorem UdpSelectRun.unique {mem : memory.Memory X M P R AD} {n : Usize} {s s1 s2 : Udp X M P R AD} {now : U64}
    {r r' : Option Usize} (sel : UdpSelectRun mem n s now s1 r) (other : NextTurn mem s now r' s2) : s2 = s1 ∧ r' = r := by
  obtain rfl := Library.ok_inj (other.retried.symm.trans sel.turn.retried)
  exact ⟨rfl, Library.ok_inj (other.next.symm.trans sel.turn.next)⟩

/-- `Udp.pull` with no SEND error owed, on the datagram `m` the row it chose sends next: it stays for `prepare`,
or it cannot go as it stands. -/
theorem udp_pull_of_next {mem : memory.Memory X M P R AD} {n i : Usize} {s s1 s' : Udp X M P R AD}
    {now : U64} {m : Meta} {p : fictionet_core.layer.Pulled Ab} (noError : s.send_error = none)
    (sel : UdpSelectRun mem n s now s1 (some i)) (first : Udp.first mem s1 i = ok (some m))
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    (p = .Nothing ∧ s' = s1) ∨ CanGo mem s1 m false ∧ Udp.unsendable mem s1 i = ok (p, s') := by
  cases pulls_of_pull mem run with
  | owed owes => cases noError.symm.trans owes
  | idle _ turn => exact .inl ⟨rfl, (sel.unique turn).1⟩
  | empty _ turn _ => exact .inl ⟨rfl, (sel.unique turn).1⟩
  | ready _ turn _ _ => exact .inl ⟨rfl, (sel.unique turn).1⟩
  | judged _ turn first' cannot verdict =>
    obtain ⟨rfl, is_⟩ := sel.unique turn
    obtain rfl := Option.some.inj is_
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans first'))
    exact .inr ⟨cannot, unsendable_of_run mem verdict⟩

/-- Such a pull leaves the report slot as it is. -/
theorem udp_pull_frame {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}
    {p : fictionet_core.layer.Pulled Ab} (noError : s.send_error = none)
    (run : (UdpTakes mem).pull s now = ok (p, s')) : UdpPullFrame s s' := by
  cases pulls_of_pull mem run with
  | owed owes => cases noError.symm.trans owes
  | idle _ turn => exact (NextTurn.frame turn)
  | empty _ turn _ => exact (NextTurn.frame turn)
  | ready _ turn _ _ => exact (NextTurn.frame turn)
  | judged _ turn _ _ verdict =>
    refine (NextTurn.frame turn).trans ?_
    cases verdict with
    | empty => rfl
    | checked _ drop _ =>
      cases drop with
      | kept => rfl
      | dropped refuse => cases (refuse_effect mem _ _ _).1 refuse <;> rfl

/-- With no SEND error owed `pull` chose a row; with none chosen it answers nothing and leaves the choice's state. -/
theorem udp_pull_selects {mem : memory.Memory X M P R AD} (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {n : Usize} {now : U64} {p : fictionet_core.layer.Pulled Ab}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (noError : s.send_error = none)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    ∃ r s1, UdpSelectRun mem n s now s1 r ∧ (r = none → p = .Nothing ∧ s' = s1) := by
  cases pulls_of_pull mem run with
  | owed owes => cases noError.symm.trans owes
  | idle _ turn => exact ⟨_, _, udp_select_of_turn laws count turn, fun _ => ⟨rfl, rfl⟩⟩
  | empty _ turn _ | ready _ turn _ _ | judged _ turn _ _ _ => exact ⟨_, _, udp_select_of_turn laws count turn, nofun⟩

/-- A row whose socket has more or fewer datagrams waiting. -/
theorem UdpRowKept.of_row {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {j : Usize} {sock : Socket M P}
    {waiting : Usize} (one : OneRow mem s s' j sock { sock with waiting }) (i : Usize) :
    UdpRowKept mem s.rows s'.rows i := by
  by_cases here : i = j
  · subst here
    refine ⟨fun absent => ?_, fun old there => ⟨waiting, ?_⟩⟩
    · rw [one.read] at absent; cases Library.ok_inj absent
    · obtain rfl := Option.some.inj (Library.ok_inj (one.read.symm.trans there)); exact one.written
  · unfold UdpRowKept; rw [one.other i here]; exact UdpRowKept.refl mem _ i

/-- `prepare` changes how many datagrams wait and the sender selection. -/
theorem udp_prepare_kept {mem : memory.Memory X M P R AD} {n : Usize} (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u u' : Udp X M P R AD} {now : U64} {answer : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem u now = ok (answer, u')) :
    UdpPullFrame u u' ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u'.rows = ok n ∧
      ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i := by
  have of_turn {r : Option Usize} {s1 : Udp X M P R AD} {chosen : Usize} (turn : NextTurn mem u now r s1) :
      UdpPullFrame u { s1 with chosen := chosen } ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n ∧
        ∀ i, i.val < n.val → UdpRowKept mem u.rows s1.rows i := by
    have select := udp_select_of_turn rows count turn
    refine ⟨?_, select.count, select.rows⟩
    have frame := select.frame
    unfold UdpPullFrame at frame ⊢
    rw [frame]
  cases prepares_of_prepare mem run with
  | owed => exact ⟨rfl, count, fun i _ => .refl mem _ i⟩
  | idle _ turn | empty _ turn _ | unfit _ turn _ _ | ready _ turn _ _ _ _ _ _ => exact of_turn turn

end UdpLayerTop
