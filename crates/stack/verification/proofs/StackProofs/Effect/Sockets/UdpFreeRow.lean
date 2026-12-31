import CoreProofs.Lemmas.Loop.For
import FictionetStack.Groups.sockets_udp_UdpSockets_free_row_loop
import StackProofs.Lemmas.SliceWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage

/-! # `UdpSockets.free_row`, the one place proofs read it

The walk over the table for the row that a new socket gets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {table : sockets.udp.UdpSockets UM UE U P Rows Addr} {at_ : Usize} {least : QueueSizes}

/-- `free` says yes of a row whose entry is free and can be used once more. -/
theorem udpSockets_free_iff {entries : Slice sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries) :
    ∃ yes, sockets.udp.UdpSockets.free udp table at_ = ok yes ∧
      (yes = true ↔ ∃ e, entries[at_]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX) := by
  unfold sockets.udp.UdpSockets.free
  simp only [read, core.slice.Slice.get, Std.bind_ok]
  cases entries[at_]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some e => cases state : e.state <;> simp [state]

/-- Queues of the size `a` take fewer octets than those of the size `b`, or as many for fewer datagrams. -/
def UdpSmaller (a b : QueueSizes) : Prop :=
  a.payload_bytes.val < b.payload_bytes.val ∨ a.payload_bytes.val = b.payload_bytes.val ∧ a.entries.val < b.entries.val

/-- A new socket can have the row at `at_`: the row is free, and its queues have the sizes `held`, which are at least
`least` and less than the address space. -/
structure UdpRowSuits (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (least : QueueSizes) (at_ : Usize) (held : QueueSizes) : Prop where
  inside : ∃ rows, sockets.udp.UdpSockets.rows udp table = ok rows ∧ at_.val < rows.val
  free : sockets.udp.UdpSockets.free udp table at_ = ok true
  has : fictionet_layer_udp.Udp.queue_sizes (udpMemOf udp) table.udp at_ = ok (some held)
  entries : least.entries.val ≤ held.entries.val
  octets : least.payload_bytes.val ≤ held.payload_bytes.val
  small : UdpSmaller held ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩

/-- What the walk answers: of the rows that suit, the one with the smallest queues, and of several the first. -/
def UdpRowPicked (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (least : QueueSizes) : Option Usize → Prop
  | none => ∀ i held, ¬ UdpRowSuits udp table least i held
  | some at_ => ∃ size, UdpRowSuits udp table least at_ size ∧ ∀ i held, UdpRowSuits udp table least i held →
      ¬ UdpSmaller held size ∧ (i.val < at_.val → UdpSmaller size held)

private theorem smaller_returns (a b : QueueSizes) :
    ∃ yes, sockets.udp.smaller a b = ok yes ∧ (yes = true ↔ UdpSmaller a b) := by
  refine ⟨_, rfl, ?_⟩
  simp only [UdpSmaller, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, UScalar.eq_equiv]

/-- The walk so far: `found` is the row to answer if no later one is better, and its queues have the size `fewest`. -/
private structure Walked (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) (least : QueueSizes) (at_ : Usize) (found : Option Usize)
    (fewest : QueueSizes) : Prop where
  none_ : found = none → fewest = ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩
  some_ : ∀ i, found = some i → i.val < at_.val ∧ UdpRowSuits udp table least i fewest
  passed : ∀ i held, i.val < at_.val → UdpRowSuits udp table least i held →
    ¬ UdpSmaller held fewest ∧ ∀ j, found = some j → i.val < j.val → UdpSmaller fewest held

/-- `free_row` answers. -/
theorem udpSockets_free_row_spec
    (sizes : ∀ i, ∃ held, fictionet_layer_udp.Udp.queue_sizes (udpMemOf udp) table.udp i = ok held)
    {rows : Usize} (counted : sockets.udp.UdpSockets.rows udp table = ok rows) {entries : Slice sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries) {least : QueueSizes} :
    ∃ found, sockets.udp.UdpSockets.free_row udp table least = ok found ∧ UdpRowPicked udp table least found := by
  have walk (at_ : Usize) (found : Option Usize) (fewest : QueueSizes) (walked : Walked udp table least at_ found fewest) :
      ∃ out, sockets.udp.UdpSockets.free_row_loop udp table least rows found fewest.entries fewest.payload_bytes at_ =
        ok out ∧ UdpRowPicked udp table least out := by
    generalize distance : rows.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ found fewest with
    | _ left ih =>
    subst left
    have stops (last : ∀ i held, at_.val ≤ i.val → UdpRowSuits udp table least i held → ¬ UdpSmaller held fewest) :
        UdpRowPicked udp table least found := by
      cases found with
      | none =>
        intro i held suits
        have fewer : UdpSmaller held fewest := walked.none_ rfl ▸ suits.small
        by_cases before : i.val < at_.val
        · exact (walked.passed i held before suits).1 fewer
        · exact last i held (Nat.le_of_not_lt before) suits fewer
      | some j =>
        obtain ⟨before, suits⟩ := walked.some_ j rfl
        refine ⟨fewest, suits, fun i held other => ?_⟩
        by_cases early : i.val < at_.val
        · exact ⟨(walked.passed i held early other).1, (walked.passed i held early other).2 j rfl⟩
        · exact ⟨last i held (Nat.le_of_not_lt early) other, fun less => absurd (less.trans before) early⟩
    rw [sockets.udp.UdpSockets.free_row_loop.eq_def]
    split
    · next inside =>
      have inside : at_.val < rows.val := inside
      obtain ⟨more, asked, whether⟩ := smaller_returns least fewest
      simp only [asked, Std.bind_ok]
      cases more with
      | false =>
        refine ⟨found, rfl, stops fun i held _ suits fewer => ?_⟩
        have none_ := mt whether.mpr nofun
        have := suits.entries
        have := suits.octets
        simp only [UdpSmaller] at none_ fewer
        omega
      | true =>
        obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ rows inside
        obtain ⟨held, size⟩ := sizes at_
        obtain ⟨yes, free, -⟩ := udpSockets_free_iff (table := table) (at_ := at_) read
        have goes := fun found fewest walked => ih _ (by omega) next found fewest walked rfl
        -- The row at `at_` is passed over, since it doesn't suit or its queues are not smaller.
        have passes (why : ∀ held, UdpRowSuits udp table least at_ held → ¬ UdpSmaller held fewest) :
            Walked udp table least next found fewest := by
          refine ⟨walked.none_, fun i is => ⟨by have := (walked.some_ i is).1; omega, (walked.some_ i is).2⟩,
            fun i held before suits => ?_⟩
          by_cases here : i = at_
          · subst here
            exact ⟨why held suits, fun j is less => absurd (walked.some_ j is).1 (by omega)⟩
          · exact walked.passed i held (by have := mt UScalar.eq_of_val_eq here; omega) suits
        simp only [free, ↓reduceIte, size, added, Std.bind_ok]
        cases yes with
        | false =>
          simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] using
            goes _ _ (passes fun _ suits => nomatch Library.ok_inj (free.symm.trans suits.free))
        | true =>
          simp only [↓reduceIte]
          cases held with
          | none =>
            simpa only [Std.bind_ok, uncurry_apply_pair] using
              goes _ _ (passes fun _ suits => nomatch Library.ok_inj (size.symm.trans suits.has))
          | some held =>
            have mine {other} (suits : UdpRowSuits udp table least at_ other) : other = held := by
              cases Library.ok_inj (size.symm.trans suits.has); rfl
            simp only
            split
            · next octets =>
              split
              · next entries =>
                obtain ⟨fewer, asked, whether⟩ := smaller_returns held fewest
                simp only [asked, Std.bind_ok]
                cases fewer with
                | false =>
                  simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] using
                    goes _ _ (passes fun _ suits => mine suits ▸ mt whether.mpr nofun)
                | true =>
                  have fewer := whether.mp rfl
                  have small : UdpSmaller held ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩ := by
                    cases found with
                    | none => exact walked.none_ rfl ▸ fewer
                    | some i =>
                      have := (walked.some_ i rfl).2.small
                      simp only [UdpSmaller] at this fewer ⊢
                      omega
                  simp only [↓reduceIte, Std.bind_ok, uncurry_apply_pair]
                  refine goes (some at_) held ⟨nofun, fun i is => ?_, fun i other before suits => ?_⟩
                  · cases is
                    exact ⟨by omega, ⟨rows, counted, inside⟩, free, size, entries, octets, small⟩
                  · by_cases here : i = at_
                    · subst here
                      cases mine suits
                      exact ⟨by simp [UdpSmaller], fun j is less => by cases is; omega⟩
                    · have := (walked.passed i other (by have := mt UScalar.eq_of_val_eq here; omega) suits).1
                      simp only [UdpSmaller] at this fewer ⊢
                      exact ⟨by omega, fun _ _ _ => by omega⟩
              · next short =>
                simpa only [Std.bind_ok, uncurry_apply_pair] using
                  goes _ _ (passes fun _ suits => absurd (mine suits ▸ suits.entries) short)
            · next short =>
              simpa only [Std.bind_ok, uncurry_apply_pair] using
                goes _ _ (passes fun _ suits => absurd (mine suits ▸ suits.octets) short)
    · next past =>
      refine ⟨found, rfl, stops fun i held above suits => ?_⟩
      obtain ⟨_, again, inside⟩ := suits.inside
      cases Library.ok_inj (counted.symm.trans again)
      exact absurd (above.trans_lt inside) past
  unfold sockets.udp.UdpSockets.free_row
  simp only [counted, Std.bind_ok]
  exact walk 0#usize none ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩
    ⟨fun _ => rfl, nofun, fun i _ before => absurd before (Nat.not_lt_zero _)⟩

end StackEffect
