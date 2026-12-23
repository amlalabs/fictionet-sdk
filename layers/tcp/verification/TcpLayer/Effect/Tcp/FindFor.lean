import FictionetLayerTcp
import TcpLayer.Effect.Tcp.FindForLoop
import CoreProofs.Lemmas.Loop.For
import Library
import StorageLaws
import TcpLayer.Effect.Tcp.BoundToPeer
import TcpLayer.Effect.Tcp.MatchesPeer
import TcpLayer.Effect.Tcp.MatchesPeerEarly

/-! # `Tcp::find_for`, the one place proofs read it

`find_for` walks the host's rows in order. It answers the first row whose
`matches_peer` says `Connection`; failing that, the first row that says
`Listener` (the lowest listener that takes the segment); failing
that, none. An empty slot answers `No`.

`find_for_effect` states this as `Picks` over what each slot answers
(`Answers`). It is the only proof that unfolds `Tcp.find_for` and
`Tcp.find_for_with_loop false` for what the walk picks; the congruences (two hosts
whose slots answer alike pick alike) are corollaries here. A change to how
the Rust body is written changes this file; a change to which row it picks
changes `Picks` and the proofs that read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.find_for_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16)
  (destination_port : Std.U16) :
    fictionet_layer_tcp.Tcp.find_for memoryMemoryInst self network source_port destination_port =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      Tcp.find_for_with_loop false memoryMemoryInst self.rows network source_port
        destination_port count count 0#usize
      ) : Result (Option Std.Usize)) := rfl

end TcpEffect

namespace TcpLayerFindFor

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `matches_peer` always answers. -/
theorem matches_peer_ok {B E : Type} (row : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ m, matches_peer row net sp dp = ok m := by
  obtain ⟨b, hb⟩ : ∃ b, bound_to_peer row.bound net = ok b := by
    simp only [TcpEffect.bound_to_peer_eq]
    cases row.bound <;> cases net <;> exact ⟨_, rfl⟩
  simp only [TcpEffect.matches_peer_eq, TcpEffect.matches_peer_early_eq]
  cases row.incarnation.state <;> simp [hb] <;> (repeat' split) <;> simp

/-- Slot `j` of the table `t` answers `m` for a segment from `net` with
ports `sp`/`dp`: empty and `No`, or a row whose `matches_peer` is `m`. -/
def Answers (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (j : Usize) (m : Match) : Prop :=
  (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok none ∧ m = .No) ∨
  ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧
    matches_peer r net sp dp = ok m

variable {mem}

theorem answers_unique {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {j : Usize} {m1 m2 : Match}
    (h1 : Answers mem t net sp dp j m1) (h2 : Answers mem t net sp dp j m2) : m1 = m2 := by
  rcases h1 with ⟨r1, rfl⟩ | ⟨r1, hr1, hm1⟩ <;> rcases h2 with ⟨r2, rfl⟩ | ⟨r2, hr2, hm2⟩
  · rfl
  · rw [r1] at hr2; cases Result.ok_injective hr2
  · rw [r2] at hr1; cases Result.ok_injective hr1
  · rw [hr1] at hr2
    obtain rfl := Option.some.inj (Result.ok_injective hr2)
    rw [hm1] at hm2
    exact Result.ok_injective hm2

/-- A slot holding a row answers what `matches_peer` answers for that row. -/
theorem answers_row {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {j : Usize} {m : Match} {r : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r))
    (h : Answers mem t net sp dp j m) : matches_peer r net sp dp = ok m := by
  rcases h with ⟨empty, -⟩ | ⟨r', slot', matched⟩
  · rw [slot] at empty; cases Result.ok_injective empty
  · rw [slot] at slot'
    obtain rfl := Option.some.inj (Result.ok_injective slot')
    exact matched

/-- The listener-only scan stops at its first matching listener. Every earlier
slot answered as a connection or had no match. -/
theorem find_for_listener_effect (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (out : Option Usize) :
    Tcp.find_for_with true mem host net sp dp = ok out ↔
      ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
        Loop.LoopFirst count
          (fun i => Answers mem host.rows net sp dp i .Connection ∨ Answers mem host.rows net sp dp i .No)
          (fun i result => Answers mem host.rows net sp dp i .Listener ∧ result = some i)
          none 0#usize out := by
  let scan := fun count i => Tcp.find_for_with_loop true mem host.rows net sp dp count count i
  let skips := fun i => Answers mem host.rows net sp dp i .Connection ∨ Answers mem host.rows net sp dp i .No
  let hits := fun i result => Answers mem host.rows net sp dp i .Listener ∧ result = some i
  have reads (count start : Usize) (result : Option Usize) :
      scan count start = ok result ↔ Loop.LoopFirst count skips hits none start result := by
    refine Loop.loopSearch_iff (scan count) count skips hits none ?_ ?_ start result
    · intro i res past
      dsimp only [scan]
      rw [TcpEffect.Tcp.find_for_listener_loop_eq]
      simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
    · intro i next res below advance
      dsimp only [scan]
      rw [TcpEffect.Tcp.find_for_listener_loop_eq, ite_eq_left (show i < count from below)]
      constructor
      · intro run
        obtain ⟨row, read, step⟩ := Library.bind_ok_inv run
        cases row with
        | none =>
          simp only [bind_ok, advance] at step
          exact Or.inr ⟨Or.inr (Or.inl ⟨read, rfl⟩), step⟩
        | some row =>
          obtain ⟨kind, matched, rest⟩ := Library.bind_ok_inv step
          cases kind with
          | Listener => exact Or.inl ⟨Or.inr ⟨row, read, matched⟩, (Result.ok_injective rest).symm⟩
          | Connection =>
            simp only [advance, bind_ok] at rest
            exact Or.inr ⟨Or.inl (Or.inr ⟨row, read, matched⟩), rest⟩
          | No =>
            simp only [advance, bind_ok] at rest
            exact Or.inr ⟨Or.inr (Or.inr ⟨row, read, matched⟩), rest⟩
      · rintro (⟨listener, rfl⟩ | ⟨pass, rest⟩)
        · rcases listener with ⟨_, impossible⟩ | ⟨row, read, matched⟩
          · cases impossible
          · simp only [read, bind_ok, matched]
        · rcases pass with connection | unmatched
          · rcases connection with ⟨_, impossible⟩ | ⟨row, read, matched⟩
            · cases impossible
            · simpa only [read, bind_ok, matched, advance] using rest
          · rcases unmatched with ⟨read, _⟩ | ⟨row, read, matched⟩
            · simpa only [read, bind_ok, advance] using rest
            · simpa only [read, bind_ok, matched, advance] using rest
  change (do
    let count ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows
    scan count 0#usize) = ok out ↔ _
  constructor
  · intro run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    exact ⟨count, counted, (reads _ _ _).mp run⟩
  · rintro ⟨count, counted, run⟩
    rw [counted, bind_ok]
    exact (reads _ _ _).mpr run

/-- What the walk over `count` slots picks, given what each slot answers
(`A j m`): the first `Connection`; else the first `Listener`, with no
`Connection` anywhere; else none, every slot answering `No`. -/
inductive Picks (A : Usize → Match → Prop) (count : Usize) : Option Usize → Prop
  | connection {i : Usize} (lt : i.val < count.val) (answers : A i .Connection)
      (before : ∀ j : Usize, j.val < i.val → A j .Listener ∨ A j .No) :
      Picks A count (some i)
  | listener {i : Usize} (lt : i.val < count.val) (answers : A i .Listener)
      (before : ∀ j : Usize, j.val < i.val → A j .No)
      (after : ∀ j : Usize, i.val < j.val → j.val < count.val → A j .Listener ∨ A j .No) :
      Picks A count (some i)
  | none (all : ∀ j : Usize, j.val < count.val → A j .No) : Picks A count none

theorem Picks.mono {A B : Usize → Match → Prop} {count : Usize} {res : Option Usize}
    (hAB : ∀ j m, A j m → B j m) (p : Picks A count res) : Picks B count res := by
  cases p with
  | connection lt answers before =>
    exact .connection lt (hAB _ _ answers) (fun j hj => (before j hj).imp (hAB _ _) (hAB _ _))
  | listener lt answers before after =>
    exact .listener lt (hAB _ _ answers) (fun j hj => hAB _ _ (before j hj))
      (fun j h1 h2 => (after j h1 h2).imp (hAB _ _) (hAB _ _))
  | none all => exact .none (fun j hj => hAB _ _ (all j hj))

private theorem extend {P : Usize → Prop} {a a1 : Usize}
    (pre : ∀ j : Usize, j.val < a.val → P j) (here : P a) (succ : a1.val = a.val + 1) :
    ∀ j : Usize, j.val < a1.val → P j := by
  intro j hj
  by_cases lt : j.val < a.val
  · exact pre j lt
  · have same : j = a := UScalar.eq_of_val_eq (by omega)
    subst same
    exact here

/-- What a `Picks` says of a slot the walk has not passed yet. -/
private theorem picks_at {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {count at_ : Usize} {res : Option Usize}
    (p : Picks (Answers mem t net sp dp) count res) (hlt : at_.val < count.val)
    (pre : ∀ j : Usize, j.val < at_.val →
      Answers mem t net sp dp j .Listener ∨ Answers mem t net sp dp j .No) :
    ∃ m, Answers mem t net sp dp at_ m ∧ (m = .Connection → res = some at_) := by
  cases p with
  | @connection i lt answers before =>
    rcases Nat.lt_trichotomy at_.val i.val with h | h | h
    · rcases before at_ h with a | a
      · exact ⟨_, a, fun e => by cases e⟩
      · exact ⟨_, a, fun e => by cases e⟩
    · have same : at_ = i := UScalar.eq_of_val_eq h
      subst same
      exact ⟨_, answers, fun _ => rfl⟩
    · rcases pre i h with a | a <;> cases answers_unique answers a
  | @listener i lt answers before after =>
    rcases Nat.lt_trichotomy at_.val i.val with h | h | h
    · exact ⟨_, before at_ h, fun e => by cases e⟩
    · have same : at_ = i := UScalar.eq_of_val_eq h
      subst same
      exact ⟨_, answers, fun e => by cases e⟩
    · rcases after at_ h hlt with a | a
      · exact ⟨_, a, fun e => by cases e⟩
      · exact ⟨_, a, fun e => by cases e⟩
  | none all => exact ⟨_, all at_ hlt, fun e => by cases e⟩

/-- The walk from `at_` with the lowest listener so far `listener`
(`count` for none yet) answers `res` exactly when the slots pick `res`. -/
theorem find_for_loop_iff (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (count : Usize) :
    ∀ (fuel : Nat) (listener at_ : Usize) (res : Option Usize),
      count.val - at_.val ≤ fuel → at_.val ≤ count.val →
      (∀ j : Usize, j.val < at_.val →
        Answers mem t net sp dp j .Listener ∨ Answers mem t net sp dp j .No) →
      ((listener = count ∧ ∀ j : Usize, j.val < at_.val → Answers mem t net sp dp j .No) ∨
        (listener.val < at_.val ∧ Answers mem t net sp dp listener .Listener ∧
          ∀ j : Usize, j.val < listener.val → Answers mem t net sp dp j .No)) →
      (Tcp.find_for_with_loop false mem t net sp dp count listener at_ = ok res ↔
        Picks (Answers mem t net sp dp) count res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro listener at_ res hfuel hle pre lis
    exact done (by omega) pre lis
  | succ fuel ih =>
    intro listener at_ res hfuel hle pre lis
    by_cases hlt : at_.val < count.val
    · obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ count hlt
      have hlt' : at_ < count := hlt
      rw [TcpEffect.Tcp.find_for_loop_eq]
      simp only [hlt', ↓reduceIte]
      -- The walk goes on from `at1` with the slot at `at_` answering `m`.
      have next : ∀ m, Answers mem t net sp dp at_ m → m ≠ .Connection →
          ∀ listener1 : Usize,
            (m = .Listener → listener1 = if listener = count then at_ else listener) →
            (m = .No → listener1 = listener) →
            (Tcp.find_for_with_loop false mem t net sp dp count listener1 at1 = ok res ↔
              Picks (Answers mem t net sp dp) count res) := by
        intro m here notConn listener1 isL isN
        apply ih listener1 at1 res (by omega) (by omega)
        · apply extend pre _ hat1v
          cases m with
          | Connection => exact absurd rfl notConn
          | Listener => exact Or.inl here
          | No => exact Or.inr here
        · cases m with
          | Connection => exact absurd rfl notConn
          | Listener =>
            rw [isL rfl]
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte]
              rcases lis with ⟨-, allNo⟩ | ⟨llt, -, -⟩
              · exact Or.inr ⟨by omega, here, allNo⟩
              · exfalso; rw [hlc] at llt; omega
            · simp only [hlc, ↓reduceIte]
              rcases lis with ⟨same, -⟩ | ⟨llt, lans, lbefore⟩
              · exact absurd same hlc
              · exact Or.inr ⟨by omega, lans, lbefore⟩
          | No =>
            rw [isN rfl]
            rcases lis with ⟨same, allNo⟩ | ⟨llt, lans, lbefore⟩
            · exact Or.inl ⟨same, extend allNo here hat1v⟩
            · exact Or.inr ⟨by omega, lans, lbefore⟩
      constructor
      · intro h
        obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
        cases o with
        | none =>
          simp only [] at h
          rw [hat1, bind_ok] at h
          exact (next .No (Or.inl ⟨ho, rfl⟩) (fun e => by cases e) listener
            (fun e => by cases e) (fun _ => rfl)).mp h
        | some r =>
          simp only [] at h
          obtain ⟨m, hm, h⟩ := Library.bind_ok_inv h
          have here : Answers mem t net sp dp at_ m := Or.inr ⟨r, ho, hm⟩
          cases m with
          | Connection =>
            simp only [] at h
            obtain rfl := Result.ok_injective h
            exact .connection hlt here pre
          | Listener =>
            simp only [] at h
            obtain ⟨listener1, hl1, h⟩ := Library.bind_ok_inv h
            rw [hat1, bind_ok] at h
            refine (next .Listener here (fun e => by cases e) listener1 (fun _ => ?_)
              (fun e => by cases e)).mp h
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte] at hl1 ⊢; exact (Result.ok_injective hl1).symm
            · simp only [hlc, ↓reduceIte] at hl1 ⊢; exact (Result.ok_injective hl1).symm
          | No =>
            simp only [] at h
            rw [hat1, bind_ok] at h
            exact (next .No here (fun e => by cases e) listener (fun e => by cases e)
              (fun _ => rfl)).mp h
      · intro p
        obtain ⟨m, here, conn⟩ := picks_at p hlt pre
        rcases here with ⟨ho, rfl⟩ | ⟨r, ho, hm⟩
        · rw [ho, bind_ok]
          simp only []
          rw [hat1, bind_ok]
          exact (next .No (Or.inl ⟨ho, rfl⟩) (fun e => by cases e) listener
            (fun e => by cases e) (fun _ => rfl)).mpr p
        · rw [ho, bind_ok]
          simp only []
          rw [hm, bind_ok]
          have here : Answers mem t net sp dp at_ m := Or.inr ⟨r, ho, hm⟩
          cases m with
          | Connection => simp only []; rw [conn rfl]
          | Listener =>
            simp only []
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte, bind_ok, hat1]
              exact (next .Listener here (fun e => by cases e) at_ (fun _ => by simp [hlc])
                (fun e => by cases e)).mpr p
            · simp only [hlc, ↓reduceIte, bind_ok, hat1]
              exact (next .Listener here (fun e => by cases e) listener (fun _ => by simp [hlc])
                (fun e => by cases e)).mpr p
          | No =>
            simp only []
            rw [hat1, bind_ok]
            exact (next .No here (fun e => by cases e) listener (fun e => by cases e)
              (fun _ => rfl)).mpr p
    · exact done (by omega) pre lis
where
  /-- The walk past the last slot answers the lowest listener, or none. -/
  done {listener at_ : Usize} {res : Option Usize} (hend : at_.val = count.val)
      (pre : ∀ j : Usize, j.val < at_.val →
        Answers mem t net sp dp j .Listener ∨ Answers mem t net sp dp j .No)
      (lis : (listener = count ∧ ∀ j : Usize, j.val < at_.val → Answers mem t net sp dp j .No) ∨
        (listener.val < at_.val ∧ Answers mem t net sp dp listener .Listener ∧
          ∀ j : Usize, j.val < listener.val → Answers mem t net sp dp j .No)) :
      Tcp.find_for_with_loop false mem t net sp dp count listener at_ = ok res ↔
        Picks (Answers mem t net sp dp) count res := by
    rw [TcpEffect.Tcp.find_for_loop_eq]
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    rcases lis with ⟨rfl, allNo⟩ | ⟨llt, lans, lbefore⟩
    · have notLt : ¬ (listener < listener) := fun h => by have : listener.val < listener.val := h; omega
      simp only [notLt, ↓reduceIte]
      constructor
      · intro h
        obtain rfl := Result.ok_injective h
        exact .none (fun j hj => allNo j (by omega))
      · intro p
        cases p with
        | connection lt answers _ => cases answers_unique answers (allNo _ (by omega))
        | listener lt answers _ _ => cases answers_unique answers (allNo _ (by omega))
        | none _ => rfl
    · have hl : listener < count := by show listener.val < count.val; omega
      simp only [hl, ↓reduceIte]
      constructor
      · intro h
        obtain rfl := Result.ok_injective h
        exact .listener (by omega) lans lbefore (fun j _ h2 => pre j (by omega))
      · intro p
        cases p with
        | @connection i lt answers _ =>
          rcases pre i (by omega) with a | a <;> cases answers_unique answers a
        | @listener i lt answers before after =>
          rcases Nat.lt_trichotomy i.val listener.val with h | h | h
          · cases answers_unique answers (lbefore i h)
          · rw [UScalar.eq_of_val_eq h]
          · cases answers_unique lans (before listener h)
        | none all => cases answers_unique lans (all listener (by omega))

/-- `find_for` answers `res` exactly when, over the host's row count, the
slots pick `res`. -/
theorem find_for_effect (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (res : Option Usize) :
    Tcp.find_for mem s net sp dp = ok res ↔
      ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        Picks (Answers mem s.rows net sp dp) count res := by
  have start := fun (count : Usize) =>
    find_for_loop_iff (mem := mem) s.rows net sp dp count count.val count 0#usize res (by omega)
      (by simp) (fun j hj => by simp at hj) (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
  simp only [TcpEffect.Tcp.find_for_eq]
  constructor
  · intro h
    obtain ⟨count, hc, h⟩ := Library.bind_ok_inv h
    exact ⟨count, hc, (start count).mp h⟩
  · rintro ⟨count, hc, p⟩
    rw [hc, bind_ok]
    exact (start count).mpr p

/-! ## Congruence: hosts whose slots answer alike pick alike -/

/-- Two tables with the same count whose slots answer alike (each slot the
same read, or rows that `matches_peer` alike) give the same `find_for`. -/
theorem find_for_congr_answers {s1 s2 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hans : ∀ j m, Answers mem s1.rows net sp dp j m → Answers mem s2.rows net sp dp j m)
    {res : Option Usize} (h : Tcp.find_for mem s1 net sp dp = ok res) :
    Tcp.find_for mem s2 net sp dp = ok res := by
  obtain ⟨count, hc, p⟩ := (find_for_effect s1 net sp dp res).mp h
  exact (find_for_effect s2 net sp dp res).mpr ⟨count, hcount.trans hc, p.mono hans⟩

/-- Slots that read the same, or both hold rows `matches_peer` reads
alike, answer alike. -/
theorem answers_of_match {t1 t2 : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hsame : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j ∨
      ∃ r1 r2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j = ok (some r1) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j = ok (some r2) ∧
        matches_peer r1 net sp dp = matches_peer r2 net sp dp)
    (j : Usize) (m : Match) (h : Answers mem t2 net sp dp j m) : Answers mem t1 net sp dp j m := by
  rcases hsame j with heq | ⟨r1, r2, h1, h2, hm⟩
  · unfold Answers; rw [heq]; exact h
  · rcases h with ⟨hn, -⟩ | ⟨r, hr, hmr⟩
    · rw [h2] at hn; cases Result.ok_injective hn
    · rw [h2] at hr
      obtain rfl := Option.some.inj (Result.ok_injective hr)
      exact Or.inr ⟨r1, h1, hm.trans hmr⟩

/-- Tables whose rows all read the same answer alike. -/
theorem answers_of_rows {t1 t2 : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hrow : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j)
    (j : Usize) (m : Match) (h : Answers mem t1 net sp dp j m) : Answers mem t2 net sp dp j m := by
  unfold Answers; rw [hrow]; exact h

/-- Hosts with the same row table answer the same. -/
theorem find_for_of_rows {s s' : Tcp M Bf Rn Rw Ow} (sameRows : s'.rows = s.rows)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s' net sp dp = Tcp.find_for mem s net sp dp := by
  simp only [TcpEffect.Tcp.find_for_eq]
  rw [sameRows]

/-- What `find_for` answered on `s` it answers on a host with the same row table. -/
theorem find_for_same {s s' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {r : Result (Option Usize)} (find : Tcp.find_for mem s net sp dp = r)
    (sameRows : s'.rows = s.rows) : Tcp.find_for mem s' net sp dp = r :=
  (find_for_of_rows sameRows net sp dp).trans find

/-- Hosts with the same row table answer the same, for the listener-only scan too. -/
theorem find_for_with_of_rows {s s' : Tcp M Bf Rn Rw Ow} (sameRows : s'.rows = s.rows)
    (first : Bool) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for_with first mem s' net sp dp = Tcp.find_for_with first mem s net sp dp := by
  unfold Tcp.find_for_with
  rw [sameRows]

/-- Where the row count fails, two hosts whose counts agree fail alike. -/
theorem find_for_with_of_count_fails {s s' : Tcp M Bf Rn Rw Ow}
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (fails : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ≠ ok n)
    (first : Bool) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for_with first mem s' net sp dp = Tcp.find_for_with first mem s net sp dp := by
  unfold Tcp.find_for_with
  rw [sameCount]
  cases counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows with
  | ret n => exact absurd counted (fails n)
  | vis e k =>
    simp only [bind_vis]
    cases e
    congr 1
    funext x
    cases x
  | div => simp

/-- When every slot below the row count answers, `find_for` answers. -/
theorem find_for_ok_of_answers
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (every : ∀ j : Usize, j.val < count.val → ∃ m, Answers mem s.rows net sp dp j m) :
    ∃ res, Tcp.find_for mem s net sp dp = ok res := by
  -- The walk picks the first connection, else the first listener, else none.
  have walk : ∀ (fuel : Nat) (listener at_ : Usize), count.val - at_.val ≤ fuel →
      ∃ res, Tcp.find_for_with_loop false mem s.rows net sp dp count listener at_ = ok res := by
    intro fuel
    induction fuel with
    | zero =>
      intro listener at_ hfuel
      rw [TcpEffect.Tcp.find_for_loop_eq]
      have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
      simp only [hge, ↓reduceIte]
      split <;> exact ⟨_, rfl⟩
    | succ fuel ih =>
      intro listener at_ hfuel
      rw [TcpEffect.Tcp.find_for_loop_eq]
      by_cases hlt : at_ < count
      · have hltv : at_.val < count.val := hlt
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ count hltv
        simp only [hlt, ↓reduceIte]
        obtain ⟨m, here⟩ := every at_ hltv
        rcases here with ⟨ho, rfl⟩ | ⟨r, ho, hm⟩
        · rw [ho, bind_ok]; simp only []; rw [hat1, bind_ok]
          exact ih listener at1 (by omega)
        · rw [ho, bind_ok]; simp only []; rw [hm, bind_ok]
          cases m with
          | Connection => exact ⟨_, rfl⟩
          | Listener =>
            simp only []
            by_cases hlc : listener = count
            · simp only [hlc, ↓reduceIte, bind_ok, hat1]; exact ih at_ at1 (by omega)
            · simp only [hlc, ↓reduceIte, bind_ok, hat1]; exact ih listener at1 (by omega)
          | No => simp only []; rw [hat1, bind_ok]; exact ih listener at1 (by omega)
      · simp only [hlt, ↓reduceIte]
        split <;> exact ⟨_, rfl⟩
  simp only [TcpEffect.Tcp.find_for_eq]
  rw [hc, bind_ok]
  exact walk count.val count 0#usize (by omega)

private theorem row_answer_exists
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rows : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (i : Usize) :
    ∃ kind, Answers mem rows net sp dp i kind := by
  obtain ⟨row, _, read, _⟩ := laws.1 rows i
  cases row with
  | none => exact ⟨.No, .inl ⟨read, rfl⟩⟩
  | some row =>
    obtain ⟨kind, matched⟩ := matches_peer_ok row net sp dp
    exact ⟨kind, .inr ⟨row, read, matched⟩⟩

/-- Listener-only lookup answers using the same lawful row reads as full lookup. -/
theorem find_for_listener_ok
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (host : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count) :
    ∃ result, Tcp.find_for_with true mem host net sp dp = ok result := by
  have scan :
      ∃ result, Loop.LoopFirst count
        (fun i => Answers mem host.rows net sp dp i .Connection ∨ Answers mem host.rows net sp dp i .No)
        (fun i result => Answers mem host.rows net sp dp i .Listener ∧ result = some i)
        none 0#usize result := by
    apply Loop.LoopFirst.exists_of_step
    intro i _ _
    obtain ⟨kind, answer⟩ := row_answer_exists (mem := mem) laws host.rows net sp dp i
    cases kind with
    | Connection => exact .inl (.inl answer)
    | Listener => exact .inr ⟨some i, answer, rfl⟩
    | No => exact .inl (.inr answer)
  obtain ⟨result, found⟩ := scan
  exact ⟨result, (find_for_listener_effect host net sp dp result).mpr ⟨count, counted, found⟩⟩

/-- Over lawful rows `find_for` always answers. -/
theorem find_for_ok
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ res, Tcp.find_for mem s net sp dp = ok res := by
  exact find_for_ok_of_answers s net sp dp hc (fun i _ => row_answer_exists (mem := mem) hRows s.rows net sp dp i)

end TcpLayerFindFor
