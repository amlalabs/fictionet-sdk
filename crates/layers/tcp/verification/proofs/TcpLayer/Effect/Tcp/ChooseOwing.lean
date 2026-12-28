import FictionetLayerTcp.Groups.Tcp_choose_rows_cold_loop
import TcpLayer.Effect.Tcp.NextOwed

/-! # What `Tcp::choose_len` does while replies are owed

It asks the queue, then the rows, then the queue again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

/-- The choice while replies are owed, at the time `eff`. -/
def Tcp.chooseOwing (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) :
    Result (Option Usize × Tcp M Bf Rn Rw Ow) := do
  let (reply, asked) ← Tcp.next_owed mem s
  match reply with
  | none =>
    let (row, walked) ← Tcp.choose_rows_cold mem asked eff
    match row with
    | none => Tcp.next_owed mem walked
    | some chosen =>
      let (at_, len) := chosen
      ok (some len, { walked with prepared := .Row at_ })
  | some _ => ok (reply, asked)

variable {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {eff : U64}
  {answer : Option Usize}

/-- How it ends: with a reply, with a row's segment once every reply waits, or as the queue
answers after the rows, which can put a reset onto it. -/
inductive OwingRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (eff : U64) :
    Option Usize → Tcp M Bf Rn Rw Ow → Prop
  | reply {len : Usize} {s'} (asked : NextOwedRun mem s (some len) s') :
      OwingRun mem s eff (some len) s'
  | row {waiting walked} {at_ len : Usize} (asked : NextOwedRun mem s none waiting)
      (walk : Tcp.choose_rows_cold mem waiting eff = ok (some (at_, len), walked)) :
      OwingRun mem s eff (some len) { walked with prepared := .Row at_ }
  | after {waiting walked answer s'} (asked : NextOwedRun mem s none waiting)
      (walk : Tcp.choose_rows_cold mem waiting eff = ok (none, walked))
      (again : NextOwedRun mem walked answer s') : OwingRun mem s eff answer s'

theorem Tcp.chooseOwing_run (run : Tcp.chooseOwing mem s eff = ok (answer, s')) :
    OwingRun mem s eff answer s' := by
  obtain ⟨⟨reply, asked⟩, next, run⟩ := Library.bind_ok_inv run
  replace next := Tcp.next_owed_run next
  simp only [uncurry_apply_pair] at run
  cases reply with
  | some => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .reply next
  | none =>
    obtain ⟨⟨row, walked⟩, walk, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases row with
    | none => exact .after next walk (Tcp.next_owed_run run)
    | some chosen =>
      obtain ⟨_, _⟩ := chosen
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .row next walk

/-- What no field but the queue's two reads, and no earlier chosen place spoils, the choice keeps
when its walk does. The walk starts from the host as the queue left it. -/
theorem OwingRun.keeps {P : Tcp M Bf Rn Rw Ow → Prop} (run : OwingRun mem s eff answer s')
    (queue : ∀ t behind prepared,
      (chosenOwed t).val ≤ (chosenOwed ({ t with owed_behind := behind } : Tcp M Bf Rn Rw Ow)).val → P t →
      P { t with owed_behind := behind, prepared := prepared })
    (walk : ∀ asked row t, P asked → asked.rows = s.rows → asked.clock = s.clock →
      Tcp.choose_rows_cold mem asked eff = ok (row, t) → P t)
    (start : P s) : P s' := by
  have asks {t t' : Tcp M Bf Rn Rw Ow} {o} (asked : NextOwedRun mem t o t') (kept : P t) : P t' := by
    cases asked with
    | chosen _ ahead => exact queue _ _ _ ahead kept
    | wait ahead => exact queue _ _ _ ahead kept
  cases run with
  | reply asked => exact asks asked start
  | row asked walked =>
    cases asked with
    | wait ahead => exact queue _ _ _ le_rfl (walk _ _ _ (queue _ _ _ ahead start) rfl rfl walked)
  | after asked walked again =>
    cases asked with
    | wait ahead => exact asks again (walk _ _ _ (queue _ _ _ ahead start) rfl rfl walked)

/-- A row it chose is the one its walk answered. -/
theorem OwingRun.of_row {at_ : Usize} (run : OwingRun mem s eff answer s')
    (selected : s'.prepared = .Row at_) :
    ∃ behind len walked, answer = some len ∧ s' = { walked with prepared := .Row at_ } ∧
      Tcp.choose_rows_cold mem { s with owed_behind := behind, prepared := .Nothing } eff =
        ok (some (at_, len), walked) := by
  cases run with
  | reply asked => cases asked; cases selected
  | row asked walked =>
    cases asked
    obtain rfl := Prepared.Row.inj selected
    exact ⟨_, _, _, rfl, rfl, walked⟩
  | after _ _ again => cases again <;> cases selected

/-- A choice of nothing leaves nothing prepared. -/
theorem OwingRun.of_none (run : OwingRun mem s eff answer s') (none_ : answer = none) :
    s'.prepared = .Nothing := by
  cases run with
  | reply | row => cases none_
  | after _ _ again => cases again <;> first | rfl | cases none_

/-- While none was deferred the first reply is chosen, and no row is asked. -/
theorem Tcp.chooseOwing_first {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} (ring : TcpLayerTopInv.OwedRing lw s)
    (some_ : 0 < s.owed_len.val) (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) {reply : Owed}
    (read : TcpLayerTopInv.owedAt lw s 0 = some reply) :
    Tcp.chooseOwing mem s eff = ok (some (wireLen reply), { s with prepared := .Reset }) := by
  rw [Tcp.chooseOwing, Tcp.next_owed_first ring some_ clear read, bind_ok]
  rfl

end TcpEffect
