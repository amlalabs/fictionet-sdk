import CoreProofs.Lemmas.Loop.Admissible
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcp.Groups.Tcp_put_off_firsts_loop
import StorageLaws
import TcpLayer.Effect.Output.FirstUntimed
import Library

/-! # `Tcp::put_off_firsts`, the one place proofs read it

Goes over the connections, and puts off the first segment of each that has no timer yet. It sets the turn to each
connection it asks, and at the end to where it was. `put_off_firsts_ran` is of a call that returned, and
`put_off_firsts_walk` says that the call returns. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Machines.Storage (RowsLawful)
open Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal (prepare deferred)

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s after : Tcp M B E R O} {now clock : U64}

local notation "countRows" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count

private theorem put_off_first_passed {P Q : Tcp M B E R O → Prop} {at_ : Usize}
    (run : Tcp.put_off_first mem s at_ now clock = ok after) (start : P s)
    (turned : ∀ {a}, P a → P { a with turn := at_ })
    (put_off : ∀ {a b c header}, P a → prepare mem a now = ok (some header, b) → deferred mem b now = ok c → P c)
    (idle : ∀ {a b}, P a → prepare mem a now = ok (none, b) → Q b)
    (over : ∀ {a}, P a → Tcp.first_waits mem a at_ clock = ok false → Q a) : Q after := by
  suffices all : ∀ a r, Tcp.put_off_first_loop mem a at_ now clock = ok r → P a → Q r from all s after run start
  refine Tcp.put_off_first_loop.fixpoint_induct mem at_ now clock (motive := fun f => ∀ a r, f a = ok r → P a → Q r)
    (Loop.answers_admissible1 fun a r => P a → Q r) fun f ih a r run held => ?_
  obtain ⟨_ | _, asked, run⟩ := Library.bind_ok_inv run
  · cases Library.ok_inj run; exact over held asked
  · obtain ⟨⟨_ | _, b⟩, offered, run⟩ := Library.bind_ok_inv run
    · cases Library.ok_inj run; exact idle (turned held) offered
    · obtain ⟨c, put, run⟩ := Library.bind_ok_inv run
      exact ih c r run (put_off (turned held) offered put)

/-- `P k` holds once the first `k` places are passed. Each segment put off keeps it, and a place is passed when nothing
there waits to go first (`over`), or when TCP has nothing to send (`idle`). -/
theorem put_off_firsts_passed {P : Nat → Tcp M B E R O → Prop} {n : Usize}
    (run : Tcp.put_off_firsts mem s now = ok after) (counted : countRows s.rows = ok n) (start : P 0 s)
    (turned : ∀ {k a turn}, turn = s.turn ∨ turn.val < n.val → P k a → P k { a with turn := turn })
    (put_off : ∀ {k a b c header}, P k a → prepare mem a now = ok (some header, b) → deferred mem b now = ok c → P k c)
    (idle : ∀ {k a b}, P k a → prepare mem a now = ok (none, b) → P (k + 1) b)
    (over : ∀ {a} {at_ : Usize}, P at_ a →
      Tcp.first_waits mem a at_ (if now < s.clock then s.clock else now) = ok false → P (at_ + 1) a) : P n after := by
  unfold Tcp.put_off_firsts at run
  rw [← apply_ite ok, bind_ok, counted, bind_ok] at run
  obtain ⟨last, walk, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine turned (.inl rfl) ?_
  suffices all : ∀ a (at_ : Usize) r,
      Tcp.put_off_firsts_loop mem a now (if now < s.clock then s.clock else now) n at_ = ok r →
      at_.val ≤ n.val → P at_ a → P n r from all s _ last walk (Nat.zero_le _) start
  refine Tcp.put_off_firsts_loop.fixpoint_induct mem now _ n
    (motive := fun f => ∀ a at_ r, f a at_ = ok r → at_.val ≤ n.val → P at_ a → P n r)
    (Loop.answers_admissible2 fun a (at_ : Usize) r => at_.val ≤ n.val → P at_ a → P n r) fun f ih a at_ r run within held => ?_
  beta_reduce at run
  split at run
  · next inside =>
    obtain ⟨b, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, added', value⟩ := Loop.loopIndex_next at_ n inside
    cases Library.ok_inj (added.symm.trans added')
    refine ih b next r run (by scalar_tac) (value ▸ ?_)
    exact put_off_first_passed mem first held (turned (.inr inside)) put_off idle over
  · cases Library.ok_inj run
    rwa [show at_.val = n.val by scalar_tac] at held

/-- What each segment put off keeps holds after the call, if the last `prepare`, which has none, keeps it too, and so
does setting the turn to where it was or to a place of the table. -/
theorem put_off_firsts_ran {P : Tcp M B E R O → Prop} (run : Tcp.put_off_firsts mem s now = ok after) (start : P s)
    (turned : ∀ {a turn}, turn = s.turn ∨ (∃ n, countRows s.rows = ok n ∧ turn.val < n.val) → P a →
      P { a with turn := turn })
    (put_off : ∀ {a b c header}, P a → prepare mem a now = ok (some header, b) → deferred mem b now = ok c → P c)
    (idle : ∀ {a b}, P a → prepare mem a now = ok (none, b) → P b) : P after := by
  have ran := run
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨n, counted, -⟩ := Library.bind_ok_inv ran
  exact put_off_firsts_passed mem (P := fun _ => P) run counted start
    (fun place => turned (place.imp_right fun inside => ⟨n, counted, inside⟩)) put_off idle fun held _ => held

variable (law : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include law

private theorem first_waits_ok (s : Tcp M B E R O) (at_ : Usize) (clock : U64) :
    ∃ waits, Tcp.first_waits mem s at_ clock = ok waits := by
  obtain ⟨slot, _, read, _⟩ := law.1 s.rows at_
  unfold Tcp.first_waits
  rw [read, bind_ok]
  cases slot with
  | none => exact ⟨_, rfl⟩
  | some row =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, first_waits_eq ..⟩
      · exact ⟨_, rfl⟩

private theorem put_off_first_walk {P : Tcp M B E R O → Prop} (work : Tcp M B E R O → Nat) {at_ : Usize}
    (turned : ∀ {a}, P a → P { a with turn := at_ }) (same : ∀ a turn, work { a with turn := turn } = work a)
    (step : ∀ a, P a → (∃ b, prepare mem a now = ok (none, b) ∧ P b) ∨
      ∃ header b c, prepare mem a now = ok (some header, b) ∧ deferred mem b now = ok c ∧ P c ∧ work c < work a)
    (start : P s) : ∃ after, Tcp.put_off_first mem s at_ now clock = ok after ∧ P after := by
  induction left : work s using Nat.strong_induction_on generalizing s with
  | _ _ ih =>
    unfold Tcp.put_off_first
    rw [Tcp.put_off_first_loop.eq_1]
    obtain ⟨_ | _, asked⟩ := first_waits_ok mem law s at_ clock <;> rw [asked, bind_ok]
    · exact ⟨s, rfl, start⟩
    · obtain ⟨b, offered, done⟩ | ⟨_, b, c, offered, put, held, less⟩ := step _ (turned start)
      · exact ⟨b, by simp only [↓reduceIte, offered, bind_ok]; rfl, done⟩
      · obtain ⟨after, rest, done⟩ := ih _ (less.trans_eq ((same _ _).trans left)) held rfl
        refine ⟨after, ?_, done⟩
        simp only [↓reduceIte, offered, bind_ok, uncurry_apply_pair, core.option.Option.is_none, put]
        exact rest

/-- Each segment put off lowers `work`, so the call returns, and what each keeps holds after it. -/
theorem put_off_firsts_walk {P : Tcp M B E R O → Prop} (work : Tcp M B E R O → Nat) {n : Usize}
    (counted : countRows s.rows = ok n) (turned : ∀ {a turn}, turn = s.turn ∨ (∃ n, countRows s.rows = ok n ∧
      turn.val < n.val) → P a → P { a with turn := turn }) (same : ∀ a turn, work { a with turn := turn } = work a)
    (step : ∀ a, P a → (∃ b, prepare mem a now = ok (none, b) ∧ P b) ∨
      ∃ header b c, prepare mem a now = ok (some header, b) ∧ deferred mem b now = ok c ∧ P c ∧ work c < work a)
    (start : P s) : ∃ after, Tcp.put_off_firsts mem s now = ok after ∧ P after := by
  suffices all : ∀ clock left a (at_ : Usize), n.val - at_.val = left → P a →
      ∃ r, Tcp.put_off_firsts_loop mem a now clock n at_ = ok r ∧ P r by
    obtain ⟨r, walk, held⟩ := all (if now < s.clock then s.clock else now) _ s 0#usize rfl start
    refine ⟨_, ?_, turned (.inl rfl) held⟩
    unfold Tcp.put_off_firsts
    rw [← apply_ite ok, bind_ok, counted, bind_ok, walk, bind_ok]
  intro clock left
  induction left with
  | zero =>
    intro a at_ done held
    rw [Tcp.put_off_firsts_loop.eq_1, ite_eq_right (by scalar_tac)]
    exact ⟨a, rfl, held⟩
  | succ left ih =>
    intro a at_ todo held
    have inside : at_ < n := by scalar_tac
    obtain ⟨b, first, held⟩ := put_off_first_walk mem law work (turned (.inr ⟨n, counted, inside⟩)) same step held
    obtain ⟨next, added, value⟩ := Loop.loopIndex_next at_ n inside
    obtain ⟨r, rest, held⟩ := ih b next (by omega) held
    exact ⟨r, by rw [Tcp.put_off_firsts_loop.eq_1, ite_eq_left inside, first, bind_ok, added, bind_ok]; exact rest, held⟩

end TcpEffect
