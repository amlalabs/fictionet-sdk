import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Rfc.SendQueue
import StorageLaws
import Library

/-! # What the UDP layer's wake answers, over the physical rows

`UdpWakeAnswer` has one case for each way `Udp.wake` returns. With no deferral
recorded, `next_sender` looks from the turn on and wraps; with one recorded,
`wake_deferred` looks at every row. Nothing is asked of the state but that its
rows keep the storage laws and answer their count. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- Physical row `i` holds `sock`, which has a datagram queued to send. -/
structure UdpTxRow (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (i : Usize)
    (sock : Socket U P) : Prop where
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)
  queued : sock.tx.len ≠ 0#usize

/-- Where the scan for a sender starts. -/
def udpScanStart (turn count : Usize) : Usize := if turn < count then turn else 0#usize

/-- `j` is the first row with a queued datagram from the turn on, wrapping at the count. -/
def UdpFirstFromTurn (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (turn count j : Usize) : Prop :=
  ∃ k, k < count.val ∧ j.val = ((udpScanStart turn count).val + k) % count.val ∧
    (∃ sock, UdpTxRow mem rows j sock) ∧
    ∀ k' < k, ∀ i : Usize, i.val = ((udpScanStart turn count).val + k') % count.val →
      ∀ sock, ¬ UdpTxRow mem rows i sock

/-- Every way the UDP layer answers its wake, with the call that answers. -/
inductive UdpWakeAnswer (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) :
    U64 → Prop where
  | turnFound {count j : Usize} (undeferred : u.deferred_at = core.num.U64.MAX)
      (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
      (call : Udp.next_sender mem u = ok (some j))
      (first : UdpFirstFromTurn mem u.rows u.turn count j) : UdpWakeAnswer mem u 0#u64
  | turnEmpty (undeferred : u.deferred_at = core.num.U64.MAX)
      (call : Udp.next_sender mem u = ok none)
      (empty : ∀ i sock, ¬ UdpTxRow mem u.rows i sock) : UdpWakeAnswer mem u core.num.U64.MAX
  | ready {i : Usize} {sock : Socket U P} (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok 0#u64)
      (row : UdpTxRow mem u.rows i sock) (free : sock.deferred = false) : UdpWakeAnswer mem u 0#u64
  | held {wake : U64} (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok wake) (value : wake.val = U64.max - 1)
      (some_ : ∃ i sock, UdpTxRow mem u.rows i sock)
      (all : ∀ i sock, UdpTxRow mem u.rows i sock → sock.deferred = true) : UdpWakeAnswer mem u wake
  | quiet (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok core.num.U64.MAX)
      (empty : ∀ i sock, ¬ UdpTxRow mem u.rows i sock) : UdpWakeAnswer mem u core.num.U64.MAX

/-- The scan from the turn returns the first queued row it meets, or none when no
row is queued. -/
private theorem turn_loop (mem : memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rows : Rows) (count : Usize) (start : Nat) :
    ∀ (fuel : Nat) (at_ seen : Usize), count.val - seen.val = fuel → seen.val ≤ count.val →
      (seen.val < count.val → at_.val = (start + seen.val) % count.val) →
      (∀ k < seen.val, ∀ i : Usize, i.val = (start + k) % count.val → ∀ sock, ¬ UdpTxRow mem rows i sock) →
      ∃ found, Udp.next_sender_loop mem rows count at_ seen = ok found ∧
        match found with
        | some j => ∃ k, k < count.val ∧ j.val = (start + k) % count.val ∧ (∃ sock, UdpTxRow mem rows j sock) ∧
            ∀ k' < k, ∀ i : Usize, i.val = (start + k') % count.val → ∀ sock, ¬ UdpTxRow mem rows i sock
        | none => ∀ k < count.val, ∀ i : Usize, i.val = (start + k) % count.val → ∀ sock, ¬ UdpTxRow mem rows i sock := by
  intro fuel
  induction fuel with
  | zero =>
    intro at_ seen left le _ before
    have done : ¬ seen < count := by scalar_tac
    refine ⟨none, by rw [Udp.next_sender_loop, ite_eq_right done], fun k lt => before k (by omega)⟩
  | succ fuel ih =>
    intro at_ seen left le place before
    have lt : seen < count := by scalar_tac
    have ltVal : seen.val < count.val := lt
    have here := place ltVal
    obtain ⟨o, _, read, _⟩ := rowsLaw.1 rows at_
    have one : (1#usize : Usize).val = 1 := rfl
    have atLt : at_.val < count.val := by rw [here]; exact Nat.mod_lt _ (by omega)
    obtain ⟨seen1, seenRun, seenVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, atRun, atVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have next (clear : ∀ sock, ¬ UdpTxRow mem rows at_ sock) :
        ∃ found, (if at1 = count then Udp.next_sender_loop mem rows count 0#usize seen1
            else Udp.next_sender_loop mem rows count at1 seen1) = ok found ∧
          match found with
          | some j => ∃ k, k < count.val ∧ j.val = (start + k) % count.val ∧ (∃ sock, UdpTxRow mem rows j sock) ∧
              ∀ k' < k, ∀ i : Usize, i.val = (start + k') % count.val → ∀ sock, ¬ UdpTxRow mem rows i sock
          | none => ∀ k < count.val, ∀ i : Usize, i.val = (start + k) % count.val →
              ∀ sock, ¬ UdpTxRow mem rows i sock := by
      have step : (start + seen1.val) % count.val = (at_.val + 1) % count.val := by
        rw [seenVal, one, here, Nat.mod_add_mod, Nat.add_assoc]
      have before1 : ∀ k < seen1.val, ∀ i : Usize, i.val = (start + k) % count.val →
          ∀ sock, ¬ UdpTxRow mem rows i sock := by
        intro k inside i at_i
        by_cases old : k < seen.val
        · exact before k old i at_i
        · obtain rfl : k = seen.val := by omega
          obtain rfl : i = at_ := UScalar.eq_of_val_eq (at_i.trans here.symm)
          exact clear
      by_cases wrap : at1 = count
      · rw [ite_eq_left wrap]
        refine ih 0#usize seen1 (by omega) (by omega) (fun _ => ?_) before1
        have : at_.val + 1 = count.val := by rw [← wrap]; omega
        rw [step, this, Nat.mod_self]; rfl
      · rw [ite_eq_right wrap]
        refine ih at1 seen1 (by omega) (by omega) (fun _ => ?_) before1
        have : at1.val ≠ count.val := fun eq => wrap (UScalar.eq_of_val_eq eq)
        rw [step, Nat.mod_eq_of_lt (by omega)]; omega
    rw [Udp.next_sender_loop, ite_eq_left lt, read, Std.bind_ok]
    cases o with
    | none =>
      simp only [seenRun, atRun, Std.bind_ok]
      exact next fun sock tx => by rw [tx.row] at read; cases Library.ok_inj read
    | some sock =>
      by_cases busy : sock.tx.len > 0#usize
      · have queued : sock.tx.len ≠ 0#usize := fun eq => by rw [eq] at busy; exact absurd busy (by decide)
        exact ⟨some at_, by simp only [busy, ↓reduceIte], seen.val, ltVal, here, ⟨sock, read, queued⟩, before⟩
      · simp only [busy, ↓reduceIte, seenRun, atRun, Std.bind_ok]
        refine next fun other tx => tx.queued (UScalar.eq_of_val_eq ?_)
        cases Option.some.inj (Library.ok_inj (read.symm.trans tx.row))
        have : ¬ (0#usize : Usize).val < sock.tx.len.val := busy
        have zero : (0#usize : Usize).val = 0 := rfl
        omega

/-- The scan of every row from `at_` on, with whether a deferred row was met before. -/
private theorem deferred_loop (mem : memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (rows : Rows) (count : Usize) :
    ∀ (fuel : Nat) (at_ : Usize) (met : Bool), count.val - at_.val = fuel →
      ∃ wake, Udp.wake_deferred_loop mem rows count met at_ = ok wake ∧
        ((wake = 0#u64 ∧ ∃ i sock, UdpTxRow mem rows i sock ∧ sock.deferred = false) ∨
         (wake.val = U64.max - 1 ∧ (met = true ∨ ∃ i sock, UdpTxRow mem rows i sock) ∧
            ∀ i : Usize, at_.val ≤ i.val → i.val < count.val → ∀ sock, UdpTxRow mem rows i sock → sock.deferred = true) ∨
         (wake = core.num.U64.MAX ∧ met = false ∧
            ∀ i : Usize, at_.val ≤ i.val → i.val < count.val → ∀ sock, ¬ UdpTxRow mem rows i sock)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro at_ met left
    have done : ¬ at_ < count := by scalar_tac
    rw [Udp.wake_deferred_loop, ite_eq_right done]
    cases met with
    | false => exact ⟨_, rfl, .inr (.inr ⟨rfl, rfl, fun i _ _ => by omega⟩)⟩
    | true =>
      obtain ⟨far, run, value⟩ := Library.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by decide))
      exact ⟨far, by simpa using run, .inr (.inl ⟨by
        have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
        have one : (1#u64 : U64).val = 1 := rfl
        omega, .inl rfl, fun i _ _ => by omega⟩)⟩
  | succ fuel ih =>
    intro at_ met left
    have lt : at_ < count := by scalar_tac
    have ltVal : at_.val < count.val := lt
    obtain ⟨o, _, read, _⟩ := rowsLaw.1 rows at_
    have one : (1#usize : Usize).val = 1 := rfl
    obtain ⟨at1, atRun, atVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have split (i : Usize) (from_ : at_.val ≤ i.val) : i = at_ ∨ at1.val ≤ i.val := by
      by_cases eq : i.val = at_.val
      · exact .inl (UScalar.eq_of_val_eq eq)
      · exact .inr (by omega)
    have skip (clear : ∀ sock, ¬ UdpTxRow mem rows at_ sock) :
        ∃ wake, Udp.wake_deferred_loop mem rows count met at1 = ok wake ∧
          ((wake = 0#u64 ∧ ∃ i sock, UdpTxRow mem rows i sock ∧ sock.deferred = false) ∨
           (wake.val = U64.max - 1 ∧ (met = true ∨ ∃ i sock, UdpTxRow mem rows i sock) ∧
              ∀ i : Usize, at_.val ≤ i.val → i.val < count.val → ∀ sock, UdpTxRow mem rows i sock → sock.deferred = true) ∨
           (wake = core.num.U64.MAX ∧ met = false ∧
              ∀ i : Usize, at_.val ≤ i.val → i.val < count.val → ∀ sock, ¬ UdpTxRow mem rows i sock)) := by
      obtain ⟨wake, run, facts⟩ := ih at1 met (by omega)
      refine ⟨wake, run, ?_⟩
      rcases facts with zero | ⟨value, seen, all⟩ | ⟨value, seen, all⟩
      · exact Or.inl zero
      · refine .inr (.inl ⟨value, seen, fun i from_ inside sock tx => ?_⟩)
        rcases split i from_ with rfl | later
        · exact absurd tx (clear sock)
        · exact all i later inside sock tx
      · refine .inr (.inr ⟨value, seen, fun i from_ inside sock tx => ?_⟩)
        rcases split i from_ with rfl | later
        · exact clear sock tx
        · exact all i later inside sock tx
    rw [Udp.wake_deferred_loop, ite_eq_left lt, read, Std.bind_ok]
    cases o with
    | none =>
      simp only [atRun, Std.bind_ok]
      exact skip fun sock tx => by rw [tx.row] at read; cases Library.ok_inj read
    | some sock =>
      by_cases busy : sock.tx.len > 0#usize
      · have queued : sock.tx.len ≠ 0#usize := fun eq => by rw [eq] at busy; exact absurd busy (by decide)
        cases mark : sock.deferred with
        | false =>
          exact ⟨0#u64, by simp only [busy, ↓reduceIte, mark, Bool.false_eq_true], .inl ⟨rfl, at_, sock, ⟨read, queued⟩, mark⟩⟩
        | true =>
          simp only [busy, ↓reduceIte, mark, atRun, Std.bind_ok]
          obtain ⟨wake, run, facts⟩ := ih at1 true (by omega)
          refine ⟨wake, run, ?_⟩
          rcases facts with zero | ⟨value, _, all⟩ | ⟨_, no, _⟩
          · exact .inl zero
          · refine .inr (.inl ⟨value, .inr ⟨at_, sock, read, queued⟩, fun i from_ inside other tx => ?_⟩)
            rcases split i from_ with rfl | later
            · cases Option.some.inj (Library.ok_inj (read.symm.trans tx.row)); exact mark
            · exact all i later inside other tx
          · cases no
      · simp only [busy, ↓reduceIte, atRun, Std.bind_ok]
        refine skip fun other tx => tx.queued (UScalar.eq_of_val_eq ?_)
        cases Option.some.inj (Library.ok_inj (read.symm.trans tx.row))
        have : ¬ (0#usize : Usize).val < sock.tx.len.val := busy
        have zero : (0#usize : Usize).val = 0 := rfl
        omega

/-- The native wake returns, and its answer is one of the cases. -/
theorem udp_wake_answer (mem : memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {count : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count) :
    ∃ wake, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem u = ok wake ∧
      UdpWakeAnswer mem u wake := by
  have inside {i : Usize} {sock : Socket U P} (tx : UdpTxRow mem u.rows i sock) : i.val < count.val := by
    by_contra past
    have empty := rowsLaw.2.2.1 u.rows count i countRead (by omega)
    rw [tx.row] at empty
    cases Library.ok_inj empty
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
  by_cases recorded : u.deferred_at = core.num.U64.MAX
  · have startLt (nonempty : 0 < count.val) : (udpScanStart u.turn count).val < count.val := by
      unfold udpScanStart
      split
      · assumption
      · exact nonempty
    obtain ⟨found, run, facts⟩ := turn_loop mem rowsLaw u.rows count (udpScanStart u.turn count).val
      count.val (udpScanStart u.turn count) 0#usize rfl (Nat.zero_le _)
      (fun nonempty => (Nat.mod_eq_of_lt (startLt nonempty)).symm) (fun k none_ => absurd none_ (Nat.not_lt_zero k))
    have call : Udp.next_sender mem u = ok found := by
      unfold Udp.next_sender
      rw [countRead, Std.bind_ok]
      unfold udpScanStart at run
      by_cases fits : u.turn < count <;> simpa only [fits, ↓reduceIte, Std.bind_ok] using run
    simp only [recorded, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, call, Std.bind_ok]
    cases found with
    | some j => exact ⟨_, rfl, .turnFound recorded countRead call facts⟩
    | none =>
      refine ⟨_, rfl, .turnEmpty recorded call fun i sock tx => ?_⟩
      obtain ⟨k, lt, place⟩ := UdpLayerRfc.reach (udpScanStart u.turn count).val count.val i.val (inside tx)
      exact facts k lt i place.symm sock tx
  · obtain ⟨wake, run, facts⟩ := deferred_loop mem rowsLaw u.rows count count.val 0#usize false rfl
    have call : Udp.wake_deferred mem u = ok wake := by
      unfold Udp.wake_deferred
      rw [countRead, Std.bind_ok, run]
    have branch : (u.deferred_at != core.num.U64.MAX) = true := by simpa using recorded
    rw [ite_eq_left branch]
    refine ⟨wake, call, ?_⟩
    rcases facts with ⟨rfl, i, sock, tx, free⟩ | ⟨value, met, all⟩ | ⟨rfl, _, none_⟩
    · exact .ready recorded call tx free
    · exact .held recorded call value (met.resolve_left Bool.false_ne_true)
        fun i sock tx => all i (Nat.zero_le _) (inside tx) sock tx
    · exact .quiet recorded call fun i sock tx => none_ i (Nat.zero_le _) (inside tx) sock tx

/-- Zero exactly when a queued datagram may be tried now. -/
theorem UdpWakeAnswer.zero_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake = 0#u64 ↔ ∃ i sock, UdpTxRow mem u.rows i sock ∧
      (u.deferred_at = core.num.U64.MAX ∨ sock.deferred = false) := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have zero : (0#u64 : U64).val = 0 := rfl
  have big : 1 < U64.max := by scalar_tac
  cases answer with
  | turnFound undeferred _ _ first =>
    obtain ⟨_, _, _, ⟨sock, tx⟩, _⟩ := first
    exact ⟨fun _ => ⟨_, sock, tx, .inl undeferred⟩, fun _ => rfl⟩
  | turnEmpty _ _ empty => exact ⟨fun eq => absurd eq (by decide), fun ⟨i, sock, tx, _⟩ => absurd tx (empty i sock)⟩
  | ready _ _ row free => exact ⟨fun _ => ⟨_, _, row, .inr free⟩, fun _ => rfl⟩
  | held recorded _ value _ all =>
    refine ⟨fun eq => ?_, fun ⟨i, sock, tx, free⟩ => ?_⟩
    · rw [eq, zero] at value; omega
    · rcases free with free | free
      · exact absurd free recorded
      · rw [all i sock tx] at free; cases free
  | quiet _ _ empty => exact ⟨fun eq => absurd eq (by decide), fun ⟨i, sock, tx, _⟩ => absurd tx (empty i sock)⟩

/-- One before the maximum exactly when there are queued rows and all are deferred. -/
theorem UdpWakeAnswer.held_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake.val = U64.max - 1 ↔ u.deferred_at ≠ core.num.U64.MAX ∧ (∃ i sock, UdpTxRow mem u.rows i sock) ∧
      ∀ i sock, UdpTxRow mem u.rows i sock → sock.deferred = true := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have zero : (0#u64 : U64).val = 0 := rfl
  have big : 1 < U64.max := by scalar_tac
  cases answer with
  | turnFound undeferred => exact ⟨fun eq => by omega, fun ⟨recorded, _⟩ => absurd undeferred recorded⟩
  | turnEmpty undeferred => exact ⟨fun eq => by omega, fun ⟨recorded, _⟩ => absurd undeferred recorded⟩
  | ready _ _ row free =>
    exact ⟨fun eq => by omega, fun ⟨_, _, all⟩ => by rw [all _ _ row] at free; cases free⟩
  | held recorded _ value some_ all => exact ⟨fun _ => ⟨recorded, some_, all⟩, fun _ => value⟩
  | quiet _ _ empty => exact ⟨fun eq => by omega, fun ⟨_, ⟨i, sock, tx⟩, _⟩ => absurd tx (empty i sock)⟩

/-- The maximum exactly when every send queue is empty, whatever is recorded as deferred. -/
theorem UdpWakeAnswer.max_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake = core.num.U64.MAX ↔ ∀ i sock, ¬ UdpTxRow mem u.rows i sock := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have big : 1 < U64.max := by scalar_tac
  cases answer with
  | turnFound _ _ _ first =>
    obtain ⟨_, _, _, ⟨sock, tx⟩, _⟩ := first
    exact ⟨fun eq => absurd eq (by decide), fun empty => absurd tx (empty _ sock)⟩
  | turnEmpty _ _ empty => exact ⟨fun _ => empty, fun _ => rfl⟩
  | ready _ _ row => exact ⟨fun eq => absurd eq (by decide), fun empty => absurd row (empty _ _)⟩
  | held _ _ value some_ =>
    obtain ⟨i, sock, tx⟩ := some_
    exact ⟨fun eq => by rw [eq] at value; omega, fun empty => absurd tx (empty i sock)⟩
  | quiet _ _ empty => exact ⟨fun _ => empty, fun _ => rfl⟩

#print axioms udp_wake_answer
#print axioms UdpWakeAnswer.zero_iff
#print axioms UdpWakeAnswer.held_iff
#print axioms UdpWakeAnswer.max_iff

end StackGlue.Poll
