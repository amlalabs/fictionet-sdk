import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpRetainedBundleBindRows
import UdpLayer.Lemmas.Sim.BindFrame
import UdpLayer.Lemmas.Sim.Small

/-! # A bind on a selected row, run again over a table with other send queues

`udp_bind_at_sameNonTx`: `Udp::bind_at` on one row, and the same call on the same layer
state over a table that agrees with it in all but the send queues, answer alike, draw
from the ephemeral count alike, and leave tables that agree again in all but the send
queues. The row is the one the caller names; nothing asks that it be the first free one.
Nothing is said of a send queue: what the bind does to the queue of the row is
`udp_bind_at_selected_queue_rechecked`, on the real table. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindRequest BindOutcome)
open UdpLayerSim UdpQueue

open private port_overlaps_loop_sameNonTx from StackProofs.Top.Glue.PollUdpRetainedBundleBindRows

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- A bind on the row `at_` takes a draw for an ephemeral port: the request is one of this
host, it asks for port zero, and the socket at the row is unbound. -/
def UdpBindDraws (mem : memory.Memory UM U P Rows Addr) (s : Udp UM U P Rows Addr) (at_ : Usize)
    (req : BindRequest) : Prop :=
  Udp.bind_invalid mem s req = ok none ∧ req.port = 0#u16 ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) ∧ UdpLayerSim.Unbound mem sock

/-- What a bind from `s` to `s'` and the same bind over the other table share. -/
structure UdpBindShadowed (mem : memory.Memory UM U P Rows Addr) (n : Usize) (s : Udp UM U P Rows Addr)
    (at_ : Usize) (req : BindRequest) (outcome outcome₀ : BindOutcome) (s' s₀' : Udp UM U P Rows Addr) :
    Prop where
  /-- The same answer, with the same port or the same refusal. -/
  answer : outcome₀ = outcome
  /-- Every field but the table is the same, the count of ephemeral draws among them. -/
  fields : s₀' = { s' with rows := s₀'.rows }
  /-- The tables agree in all but the send queues. -/
  rows : SameNonTxRows mem n s'.rows s₀'.rows
  /-- A draw moves the count on by one, also when no port was free. -/
  drew : UdpBindDraws mem s at_ req → s'.ephemeral_binds = core.num.U64.wrapping_add s.ephemeral_binds 1#u64
  /-- With no draw the count stays. -/
  kept : ¬ UdpBindDraws mem s at_ req → s'.ephemeral_binds = s.ephemeral_binds

/-- A socket is unbound or not by its port and its receive queue. -/
theorem unbound_nonTx {mem : memory.Memory UM U P Rows Addr} {a b : Socket U P} (same : NonTxEq a b)
    {free : Bool}
    (is : Socket.unbound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst a = ok free) :
    Socket.unbound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst b = ok free := by
  rwa [Socket.unbound, ← same.port, ← same.rx]

/-- The source check of a socket reads its address and the host's addresses, and writes the
two stored checks and its send queue. -/
private theorem check_source_nonTx {mem : memory.Memory UM U P Rows Addr} {a b a' b' : Socket U P}
    {s4 : U32} {s6 : U128} {ad : Addr} (same : NonTxEq a b)
    (first : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst a s4 s6 ad = ok a')
    (second : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst b s4 s6 ad = ok b') : NonTxEq a' b' := by
  unfold Socket.check_source at first second
  rw [← same.address] at second
  obtain ⟨⟨o, c4, c6⟩, checked, first⟩ := Library.bind_ok_inv first
  obtain ⟨_, checked', second⟩ := Library.bind_ok_inv second
  obtain rfl := Library.ok_inj (checked.symm.trans checked')
  obtain ⟨_, _, first⟩ := Library.bind_ok_inv first
  obtain ⟨_, _, second⟩ := Library.bind_ok_inv second
  obtain rfl := Library.ok_inj first
  obtain rfl := Library.ok_inj second
  exact ⟨same.port, rfl, same.remote, same.rx, same.bootstrap, rfl, rfl⟩

/-- The write of the row, over both tables. -/
private theorem bind_row_nonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize}
    {s s' s₀' : Udp UM U P Rows Addr} {shadow : Rows} (same : SameNonTxRows mem n s.rows shadow)
    {at_ : Usize} (inside : at_.val < n.val) {req : BindRequest} {outcome outcome₀ : BindOutcome}
    (ran : BindRowRun mem s at_ req outcome s')
    (ran₀ : BindRowRun mem { s with rows := shadow } at_ req outcome₀ s₀') :
    outcome₀ = outcome ∧ s₀' = { s' with rows := s₀'.rows } ∧ SameNonTxRows mem n s'.rows s₀'.rows ∧
      s'.ephemeral_binds = s.ephemeral_binds := by
  have frame := ran.frame rows
  have frame₀ := ran₀.frame rows
  have read : ∀ {t : Rows} {o back},
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t at_ = ok (o, back) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok o := by
    intro t o back write
    obtain ⟨_, _, agrees⟩ := rows.law.agree t at_
    rw [(Prod.mk.inj (Library.ok_inj (agrees.row_mut.symm.trans write))).1] at agrees
    exact agrees.row
  cases ran with
  | missing write =>
    cases ran₀ with
    | missing write₀ =>
      refine ⟨rfl, rfl, ?_, rfl⟩
      dsimp only
      rw [rows.none_back _ _ _ write, rows.none_back _ _ _ write₀]
      exact same
    | wrote write₀ _ _ =>
      exact nomatch Library.ok_inj ((read write₀).symm.trans ((same.none_iff _ inside).mp (read write)))
  | @wrote back sock bound checked _ write bind check =>
    cases ran₀ with
    | missing write₀ =>
      exact nomatch Library.ok_inj ((read write).symm.trans ((same.none_iff _ inside).mpr (read write₀)))
    | @wrote back₀ sock₀ bound₀ checked₀ _ write₀ bind₀ check₀ =>
      have socks := same.some_eq _ _ _ inside (read write) (read write₀)
      have made : outcome₀ = outcome ∧ NonTxEq bound bound₀ := by
        by_cases zero : req.port = 0#u16
        · simp only [Socket.bind, zero, ↓reduceIte] at bind bind₀
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj bind)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj bind₀)
          exact ⟨rfl, socks⟩
        · rw [socket_bind_bound _ _ _ _ _ _ zero] at bind bind₀
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj bind)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj bind₀)
          exact ⟨rfl, rfl, rfl, rfl, socks.rx, rfl, rfl, rfl⟩
      have after := check_source_nonTx made.2 check check₀
      have at₁ := (rows.law.write _ _ _ _ write checked).rows
      have at₀ := (rows.law.write _ _ _ _ write₀ checked₀).rows
      refine ⟨made.1, rfl, ⟨frame.count.trans same.count1, frame₀.count.trans same.count2, fun i hi => ?_,
        fun i a b hi readA readB => ?_⟩, rfl⟩
      · dsimp only
        rw [at₁, at₀]
        split
        · exact ⟨fun no => (nomatch Library.ok_inj no), fun no => (nomatch Library.ok_inj no)⟩
        · exact same.none_iff i hi
      · dsimp only at readA readB
        rw [at₁] at readA
        rw [at₀] at readB
        split at readA
        · rw [ite_eq_left ‹_›] at readB
          obtain rfl := Option.some.inj (Library.ok_inj readA)
          obtain rfl := Option.some.inj (Library.ok_inj readB)
          exact after
        · rw [ite_eq_right ‹_›] at readB
          exact same.some_eq i a b hi readA readB

/-- A bind over a table that differs in the send queues alone answers the same, takes the
same draw, and leaves a table that again differs in the send queues alone. -/
theorem udp_bind_at_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize}
    {s s' s₀' : Udp UM U P Rows Addr} {shadow : Rows} (same : SameNonTxRows mem n s.rows shadow)
    {at_ : Usize} {req : BindRequest} {outcome outcome₀ : BindOutcome}
    (ran : Udp.bind_at mem s at_ req = ok (outcome, s'))
    (ran₀ : Udp.bind_at mem { s with rows := shadow } at_ req = ok (outcome₀, s₀')) :
    UdpBindShadowed mem n s at_ req outcome outcome₀ s' s₀' := by
  have overlaps : Udp.port_overlaps mem { s with rows := shadow } req = Udp.port_overlaps mem s req := by
    unfold Udp.port_overlaps
    rw [same.count1, same.count2, Std.bind_ok, Std.bind_ok]
    exact (port_overlaps_loop_sameNonTx rows same req n.val 0#usize (by simp) (by scalar_tac)).symm
  have inside : ∀ {sock}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) →
      at_.val < n.val := by
    intro sock read
    by_contra out
    exact nomatch Library.ok_inj (read.symm.trans (rows.past _ _ at_ same.count1 (by omega)))
  have invalid : Udp.bind_invalid mem { s with rows := shadow } req = Udp.bind_invalid mem s req := rfl
  unfold Udp.bind_at at ran₀
  rw [invalid] at ran₀
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | invalid refused =>
    rw [refused, Std.bind_ok] at ran₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran₀)
    exact ⟨rfl, rfl, same, fun draws => (nomatch Library.ok_inj (refused.symm.trans draws.1)), fun _ => rfl⟩
  | missing valid read =>
    have read₀ : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row shadow at_ = ok none := by
      by_cases hi : at_.val < n.val
      · exact (same.none_iff _ hi).mp read
      · exact rows.past _ _ _ same.count2 (by omega)
    simp only [valid, Std.bind_ok, read₀] at ran₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran₀)
    exact ⟨rfl, rfl, same, fun ⟨_, _, _, found, _⟩ => (nomatch Library.ok_inj (read.symm.trans found)), fun _ => rfl⟩
  | occupied valid read bound =>
    obtain ⟨sock₀, read₀, socks⟩ := same.row_some_of_left rows (inside read) read
    simp only [valid, Std.bind_ok, read₀, unbound_nonTx socks bound, Bool.false_eq_true, ↓reduceIte] at ran₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran₀)
    refine ⟨rfl, rfl, same, fun ⟨_, _, _, found, free⟩ => ?_, fun _ => rfl⟩
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans found))
    cases Library.ok_inj (bound.symm.trans free)
  | noPort valid read free zero draw select =>
    obtain ⟨sock₀, read₀, socks⟩ := same.row_some_of_left rows (inside read) read
    have select₀ := (select_ephemeral_sameNonTx rows (s := drewPort s) same req.address req.remote _).symm.trans select
    simp only [valid, Std.bind_ok, read₀, unbound_nonTx socks free, ↓reduceIte,
      zero, draw, lift, select₀] at ran₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran₀)
    exact ⟨rfl, rfl, same, fun _ => rfl, fun none_ => (none_ ⟨valid, zero, _, read, free⟩).elim⟩
  | drawn valid read free zero draw select write =>
    obtain ⟨sock₀, read₀, socks⟩ := same.row_some_of_left rows (inside read) read
    have select₀ := (select_ephemeral_sameNonTx rows (s := drewPort s) same req.address req.remote _).symm.trans select
    simp only [valid, Std.bind_ok, read₀, unbound_nonTx socks free, ↓reduceIte,
      zero, draw, lift, select₀] at ran₀
    obtain ⟨answer, fields, tables, count⟩ := bind_row_nonTx rows (s := drewPort s) same (inside read) write
      ((bind_row_effect mem _ _ _ _ _).mp ran₀)
    exact ⟨answer, fields, tables, fun _ => count, fun none_ => (none_ ⟨valid, zero, _, read, free⟩).elim⟩
  | inUse valid read free named overlap =>
    obtain ⟨sock₀, read₀, socks⟩ := same.row_some_of_left rows (inside read) read
    simp only [valid, Std.bind_ok, read₀, unbound_nonTx socks free, ↓reduceIte,
      named, overlaps, overlap] at ran₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran₀)
    exact ⟨rfl, rfl, same, fun draws => (named draws.2.1).elim, fun _ => rfl⟩
  | named valid read free named apart write =>
    obtain ⟨sock₀, read₀, socks⟩ := same.row_some_of_left rows (inside read) read
    simp only [valid, Std.bind_ok, read₀, unbound_nonTx socks free, ↓reduceIte,
      named, overlaps, apart] at ran₀
    obtain ⟨answer, fields, tables, count⟩ := bind_row_nonTx rows same (inside read) write
      ((bind_row_effect mem _ _ _ _ _).mp ran₀)
    exact ⟨answer, fields, tables, fun draws => (named draws.2.1).elim, fun _ => count⟩

#print axioms udp_bind_at_sameNonTx

end StackGlue.Poll
