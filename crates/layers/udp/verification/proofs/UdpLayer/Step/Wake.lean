import UdpLayer.Effect.WakeWaiting
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Sim.Queued

/-! # Wake

`wake_sim`: `Layer.wake` always returns in a `Sim` state: `U64.MAX` exactly
when no send is queued, and `U64.MAX - 1` when sends are queued and all of them
wait. `wake_ready`: `0` when one is queued that does not wait; `wake_later`:
not `0` when all wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What a wake at `w` short of `U64.MAX` with every queued datagram waiting
says of `s`: `w` is `U64.MAX - 1`, a deferral is set, and some row's send queue
is not empty. -/
structure WakeDeferred (s : Udp X M P R AD) (n : Usize) (w : U64) : Prop where
  /-- The wake is at `U64.MAX - 1`. -/
  at_deferral : w.val = U64.max - 1
  /-- A deferral is set. -/
  deferred : s.deferred_at ≠ core.num.U64.MAX
  /-- Some row's send queue is not empty. -/
  busy : ∃ i sock, BusyRow mem s.rows n i sock

/-- What `Layer.wake` gives from `s`, standing for the run `q` with `n` rows:
the call returns `w`; `w` is `U64.MAX` exactly when no send is queued; and
`WakeDeferred` when every queued datagram waits and `w` is short of
`U64.MAX`. -/
structure WakeOut (s : Udp X M P R AD) (q : Udp.Host.Run) (n : Usize) (w : U64) : Prop where
  /-- The call. -/
  call : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w
  /-- `U64.MAX` exactly when no send is queued. -/
  idle : q.sending = [] ↔ w = core.num.U64.MAX
  /-- With every queued datagram waiting, short of `U64.MAX`: `WakeDeferred`. -/
  deferred : AllWait mem s.rows n → w ≠ core.num.U64.MAX → WakeDeferred mem s n w

/-- What `Layer.wake` answers from `s` with `n` rows. -/
inductive Wakes (s : Udp X M P R AD) (n : Usize) : U64 → Prop
  /-- A datagram that does not wait is queued: at once. -/
  | ready {i : Usize} (free : QueuedAt mem s.rows n i) : Wakes s n 0#u64
  /-- Every queued datagram waits, and no deferral is set: never. -/
  | quiet (all : AllWait mem s.rows n) (cleared : s.deferred_at = core.num.U64.MAX) : Wakes s n core.num.U64.MAX
  /-- Every queued datagram waits, and a deferral is set. -/
  | deferred {w : U64} (all : AllWait mem s.rows n) (held : s.deferred_at ≠ core.num.U64.MAX)
      (answer : UdpEffect.WakeWaiting mem s.rows n w) : Wakes s n w

/-- `Layer.wake` answers. The only proof that unfolds it. -/
theorem wake_spec (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    ∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w ∧ Wakes mem s n w := by
  have reads (i : Usize) : ∃ slot, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok slot :=
    let ⟨slot, _, access⟩ := rows.law.agree s.rows i
    ⟨slot, access.row⟩
  obtain ⟨found, next, seen⟩ := next_sender_spec mem s n count reads
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
  rw [next, bind_ok]
  cases found with
  | some _ => exact ⟨_, rfl, .ready seen⟩
  | none =>
    by_cases cleared : s.deferred_at = core.num.U64.MAX
    · exact ⟨_, ite_eq_left cleared, .quiet seen cleared⟩
    · obtain ⟨w, call, answer⟩ := UdpEffect.wake_waiting_spec mem count reads
      exact ⟨w, (ite_eq_right cleared).trans call, .deferred seen cleared answer⟩

private theorem last_not_max {w : U64} (last : w.val = U64.max - 1) : w ≠ core.num.U64.MAX := by
  rintro rfl
  simp [core.num.U64.MAX, U64.max_eq, U64.rMax] at last

/-- `Layer.wake` always returns in any `Sim` state, returns `U64.MAX` iff no
sends are queued (`q.sending = []`), and returns `U64.MAX - 1` when all queued
datagrams wait. -/
theorem wake_sim
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (sim : Sim mem c s q ups n) :
    ∃ w : U64, WakeOut mem s q n w := by
  have none_queued := sim.none_queued rows
  obtain ⟨w, call, wakes⟩ := wake_spec mem rows sim.count
  suffices answers : (q.sending = [] ↔ w = core.num.U64.MAX) ∧
      (AllWait mem s.rows n → w ≠ core.num.U64.MAX → WakeDeferred mem s n w) from ⟨w, call, answers.1, answers.2⟩
  cases wakes with
  | ready free =>
    obtain ⟨inside, sock, read, more⟩ := free
    refine ⟨⟨fun none_ => ?_, fun h => absurd h (by decide)⟩, fun all _ => (Nat.not_lt.2 (all _ sock inside read) more).elim⟩
    rw [none_queued.1 none_ _ sock inside read] at more
    exact (Nat.not_lt_zero _ more).elim
  | quiet all cleared =>
    exact ⟨⟨fun _ => rfl, fun _ => none_queued.2 (sim.none_queued_of_all_wait cleared all)⟩, fun _ h => (h rfl).elim⟩
  | deferred _ held answer =>
    cases answer with
    | none idle => exact ⟨⟨fun _ => rfl, fun _ => none_queued.2 idle⟩, fun _ h => (h rfl).elim⟩
    | some busy last =>
      exact ⟨⟨fun none_ => (busy.nonempty (none_queued.1 none_ _ _ busy.lt busy.row)).elim,
        fun h => (last_not_max last h).elim⟩, fun _ _ => ⟨last, held, _, _, busy⟩⟩

/-- A datagram is queued that does not wait: the wake is `0`, at once. -/
theorem wake_ready (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n i : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (free : QueuedAt mem s.rows n i) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 := by
  obtain ⟨inside, sock, read, more⟩ := free
  obtain ⟨w, call, wakes⟩ := wake_spec mem rows count
  cases wakes with
  | ready => exact call
  | quiet all | deferred all => exact (Nat.not_lt.2 (all i sock inside read) more).elim

/-- Every queued datagram waits: the wake is not at once. -/
theorem wake_later (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (all : AllWait mem s.rows n) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s ≠ ok 0#u64 := by
  obtain ⟨w, call, wakes⟩ := wake_spec mem rows count
  intro now
  obtain rfl := Library.ok_inj (call.symm.trans now)
  generalize zero : (0#u64 : U64) = w at wakes
  cases wakes with
  | ready free =>
    obtain ⟨inside, sock, read, more⟩ := free
    exact Nat.not_lt.2 (all _ sock inside read) more
  | quiet => cases zero
  | deferred _ _ answer =>
    subst zero
    cases answer with
    | some _ last => simp [U64.max_eq] at last

end UdpLayerSim
