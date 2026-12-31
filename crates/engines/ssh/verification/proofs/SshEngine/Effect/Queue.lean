import SshEngine.Effect.Begin
import SshEngine.Run.Seen

/-! # The transport ring before the first offer is sent -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

variable {begun : Bool} {ready after : ring.Ring (types.Msg B N)}
    {n : Nat} {item : types.Msg B N} {added : Bool}

theorem Waiting.other (order : Waiting read peer own begun sent xs)
    (plain : ¬ Strict read peer own) (other : Other item)
    (holds : Holds ready n xs) (push : ring.Ring.push ready item = ok (added, after)) :
    ∃ ys, Holds after n ys ∧ Waiting read peer own begun sent ys := by
  have result := holds.push push
  cases added with
  | false => exact ⟨xs, result.2.symm ▸ holds, order⟩
  | true =>
    rw [ite_eq_left rfl] at result
    refine ⟨xs ++ [item], result, {
      absent := order.absent, eligible := ?_,
      quiet := fun strict => (plain strict).elim }⟩
    intro m hm
    rcases List.mem_append.mp hm with before | last
    · exact order.eligible _ before
    · cases List.mem_singleton.mp last
      exact Or.inl other

theorem Waiting.add_offer (order : Waiting read peer own false sent xs)
    (same : algorithms read msg = algorithms read own)
    (holds : Holds ready n xs) (push : ring.Ring.push ready (.Kexinit msg) = ok (added, after)) :
    ∃ ys, Holds after n ys ∧ Waiting read peer own true sent ys := by
  have extras : ∀ m ∈ xs, Other m := by
    intro m hm
    exact (order.eligible m hm).resolve_right fun h => Bool.false_ne_true h.1
  have quiet : Strict read peer own → sent = [] ∧ xs = [] := by
    intro strict
    obtain ⟨empty, rest⟩ := order.quiet strict
    exact ⟨empty, rest.resolve_right fun h => Bool.false_ne_true h.1⟩
  have result := holds.push push
  cases added with
  | false =>
    exact ⟨xs, result.2.symm ▸ holds, {
      absent := order.absent
      eligible := fun m hm => Or.inl (extras m hm)
      quiet := fun h => (quiet h).imp_right Or.inl }⟩
  | true =>
    rw [ite_eq_left rfl] at result
    refine ⟨xs ++ [.Kexinit msg], result, { absent := order.absent, eligible := ?_, quiet := ?_ }⟩
    · intro m hm
      rcases List.mem_append.mp hm with before | last
      · exact Or.inl (extras _ before)
      · right
        have key := List.mem_singleton.mp last
        have k : ∃ offer, m = .Kexinit offer ∧ algorithms read offer = algorithms read own := ⟨msg, key, same⟩
        exact ⟨rfl, k⟩
    · intro strict
      obtain ⟨empty, rfl⟩ := quiet strict
      have item : ∃ offer, ([] ++ [.Kexinit msg] : List (types.Msg B N)) = [.Kexinit offer] := ⟨msg, rfl⟩
      exact ⟨empty, Or.inr ⟨rfl, item⟩⟩

theorem Output.begin (out : Output s outs sent)
    (run : engine.Server.begin_exchange buf w a s = ok next) : Output next outs sent ∧ next.closed = s.closed := by
  rw [engine.Server.begin_exchange] at run
  obtain ⟨⟨_, mid⟩, fresh, run⟩ := bind_ok_inv run
  rw [engine.Server.fresh_offer] at fresh
  iterate 2 obtain ⟨_, -, fresh⟩ := bind_ok_inv fresh
  cases (Prod.mk.inj (Result.ok.injEq.mp fresh)).2
  iterate 3 obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, done⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp done
  exact ⟨out.frame rfl rfl, rfl⟩

theorem Seen.begin (h : Seen read peer chosen first s outs)
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    (live : s.closed = false) (id : s.identification_sent = true) (idle : s.exchange = none)
    (run : engine.Server.begin_exchange buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  obtain ⟨sent, out, stage⟩ := h
  refine ⟨sent, (out.begin run).1, ?_⟩
  have open_ : (view s).closed = false := live
  have fixed : (view s).identified = true := id
  have no : (view s).exchange = none := idle
  cases stage with
  | cold _ cold => simp [fixed] at cold
  | stopped closed => simp [open_] at closed
  | free safe => exact .free safe
  | talking _ state => have := state.current; simp [no] at this
  | lists _ _ plain fresh _ offer holds order =>
    obtain ⟨msg, x, start⟩ := begin_first read copies offer run
    obtain ⟨_, push⟩ := start.queue
    obtain ⟨ys, held, waiting⟩ := order.add_offer start.sentLists holds push
    refine .talking (x := x) held ?_
    rw [start.state]
    exact {
      live := live, identified := id, plain := plain, current := rfl, same := start.keptLists
      client := start.noPeer, pending := fun _ => ⟨fresh, start.noSkip⟩
      strict := fun ne => (ne rfl).elim, keys := start.notSent
      flight := .waiting start.fresh start.noKeys waiting }

end SshEngine.StrictRun
