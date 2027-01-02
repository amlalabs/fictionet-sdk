import FictionetLayerTcp.Groups.Tcp_choose_rows_cold_loop
import TcpLayer.Effect.Tcp.NextOwed

/-! # What `Tcp::choose_len` does while replies are owed

It asks the queue, then the rows, then the queue again. A reply goes before the
rows unless the last one to go was a reply too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

/-- The rows are asked, and the queue again when none was chosen. -/
def Tcp.chooseAfterRows (mem : memory.Memory M Bf Rn Rw Ow) (asked : Tcp M Bf Rn Rw Ow) (eff : U64)
    (reply : Bool) : Result (Option Usize × Tcp M Bf Rn Rw Ow) := do
  let (row, walked) ← Tcp.choose_rows_cold mem asked eff reply
  match row with
  | none => Tcp.next_owed mem walked
  | some chosen =>
    let (at_, len) := chosen
    ok (some len, { walked with prepared := .Row at_ })

/-- The choice while replies are owed, at the time `eff`. -/
def Tcp.chooseOwing (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) :
    Result (Option Usize × Tcp M Bf Rn Rw Ow) := do
  let (reply, asked) ← Tcp.next_owed mem s
  if asked.reply_last then Tcp.chooseAfterRows mem asked eff (core.option.Option.is_some reply)
  else if core.option.Option.is_some reply then ok (reply, asked)
  else Tcp.chooseAfterRows mem asked eff (core.option.Option.is_some reply)

variable {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {eff : U64}
  {answer : Option Usize}

/-- After the queue's answer, that answer stands or the rows are asked. -/
theorem Tcp.chooseOwing_next {reply : Option Usize} {asked : Tcp M Bf Rn Rw Ow}
    (next : Tcp.next_owed mem s = ok (reply, asked)) :
    Tcp.chooseOwing mem s eff = ok (reply, asked) ∨
      Tcp.chooseOwing mem s eff = Tcp.chooseAfterRows mem asked eff reply.isSome := by
  rw [Tcp.chooseOwing, next, bind_ok]
  simp only [uncurry_apply_pair]
  split
  · exact .inr rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

/-- How it ends: with a reply, with a row's segment, or as the queue answers after the rows, which
can put a reset onto it. The rows are asked when every reply waits or the last to go was one. -/
inductive OwingRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) :
    Option Usize → Tcp M Bf Rn Rw Ow → Prop
  | reply {len : Usize} {s'} (asked : NextOwedRun mem s (some len) s') (turn : s.reply_last = false) :
      OwingRun mem s eff (some len) s'
  | row {first waiting walked} {at_ len : Usize} (asked : NextOwedRun mem s first waiting)
      (walk : Tcp.choose_rows_cold mem waiting eff first.isSome = ok (some (at_, len), walked)) :
      OwingRun mem s eff (some len) { walked with prepared := .Row at_ }
  | after {first waiting walked answer s'} (asked : NextOwedRun mem s first waiting)
      (walk : Tcp.choose_rows_cold mem waiting eff first.isSome = ok (none, walked))
      (again : NextOwedRun mem walked answer s') : OwingRun mem s eff answer s'

theorem Tcp.chooseOwing_run (run : Tcp.chooseOwing mem s eff = ok (answer, s')) :
    OwingRun mem s eff answer s' := by
  obtain ⟨⟨reply, asked⟩, next, run⟩ := Library.bind_ok_inv run
  replace next := Tcp.next_owed_run next
  simp only [uncurry_apply_pair] at run
  have rows (run : Tcp.chooseAfterRows mem asked eff reply.isSome = ok (answer, s')) : OwingRun mem s eff answer s' := by
    obtain ⟨⟨row, walked⟩, walk, run⟩ := Library.bind_ok_inv run
    cases row with
    | none => exact .after next walk (Tcp.next_owed_run run)
    | some chosen =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .row next walk
  split at run
  · exact rows run
  · rename_i turn
    cases next with
    | chosen below passed alone read =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .reply (.chosen below passed alone read) (Bool.eq_false_iff.mpr turn)
    | wait => exact rows run

/-- What no field but the queue's two reads, and no earlier chosen place spoils, the choice keeps
when its walk does. The walk starts from the host as the queue left it. -/
theorem OwingRun.keeps {P : Tcp M Bf Rn Rw Ow → Prop} (run : OwingRun mem s eff answer s')
    (queue : ∀ t behind prepared, PassesOver mem t behind → P t →
      P { t with owed_behind := behind, prepared := prepared })
    (walk : ∀ asked reply row t, P asked → asked.rows = s.rows → asked.clock = s.clock →
      Tcp.choose_rows_cold mem asked eff reply = ok (row, t) → P t)
    (start : P s) : P s' := by
  have asks {t t' : Tcp M Bf Rn Rw Ow} {o} (asked : NextOwedRun mem t o t') (kept : P t) : P t' := by
    cases asked with
    | chosen _ passed => exact queue _ _ _ passed kept
    | wait passed => exact queue _ _ _ passed kept
  have same {o t} (asked : NextOwedRun mem s o t) : t.rows = s.rows ∧ t.clock = s.clock := by
    cases asked <;> exact ⟨rfl, rfl⟩
  cases run with
  | reply asked => exact asks asked start
  | row asked walked =>
    exact queue _ _ _ (.refl _) (walk _ _ _ _ (asks asked start) (same asked).1 (same asked).2 walked)
  | after asked walked again =>
    exact asks again (walk _ _ _ _ (asks asked start) (same asked).1 (same asked).2 walked)

/-- A row it chose is the one its walk answered. -/
theorem OwingRun.of_row {at_ : Usize} (run : OwingRun mem s eff answer s')
    (selected : s'.prepared = .Row at_) :
    ∃ behind prepared reply len walked, answer = some len ∧ s' = { walked with prepared := .Row at_ } ∧
      Tcp.choose_rows_cold mem { s with owed_behind := behind, prepared := prepared } eff reply =
        ok (some (at_, len), walked) := by
  cases run with
  | reply asked => cases asked; cases selected
  | row asked walked =>
    obtain rfl := Prepared.Row.inj selected
    cases asked <;> exact ⟨_, _, _, _, _, rfl, rfl, walked⟩
  | after _ _ again => cases again <;> cases selected

/-- A choice of nothing leaves nothing prepared. -/
theorem OwingRun.of_none (run : OwingRun mem s eff answer s') (none_ : answer = none) :
    s'.prepared = .Nothing := by
  cases run with
  | reply | row => cases none_
  | after _ _ again => cases again <;> first | rfl | cases none_

/-- While none was deferred and it is their turn the first reply is chosen, and no row is asked. -/
theorem Tcp.chooseOwing_first {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} (ring : TcpLayerTopInv.OwedRing lw s)
    (some_ : 0 < s.owed_len.val) (turn : s.reply_last = false) (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) {reply : Owed}
    (read : TcpLayerTopInv.owedAt lw s 0 = some reply) :
    Tcp.chooseOwing mem s eff = ok (some (wireLen reply), { s with prepared := .Reset }) := by
  rw [Tcp.chooseOwing, Tcp.next_owed_first ring some_ clear read, bind_ok]
  simp only [uncurry_apply_pair, turn, Bool.false_eq_true, ↓reduceIte]
  rfl

end TcpEffect
