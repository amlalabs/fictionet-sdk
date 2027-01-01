import DhcpEngine.Effect.Client.Admission
import DhcpEngine.Effect.Client.Limit
import FictionetEngineDhcp.Groups.Client_timer_room

/-! # A timer can block a packet only when due and short of a reserve -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc

namespace DhcpEffect

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

theorem timer_short {c : Client B M O Q V W S} {t : fictionet_core.Time}
    (run : Client.timer_room asRef cl inst c t = ok false) :
    clTimerShort asRef cl inst c t := by
  rw [Client.timer_room] at run
  obtain ⟨wake, hw, run⟩ := bind_eq_ok.mp run
  obtain ⟨due, hd, run⟩ := bind_eq_ok.mp run
  cases due with
  | false => simp at run
  | true =>
    constructor
    · cases wake with
      | none => simp [fictionet_core.Time.due] at hd
      | some w => exact ⟨w, hw, (UScalar.le_equiv _ _).mp (of_decide_eq_true (ok_inj hd))⟩
    obtain ⟨needed, hn, run⟩ := bind_eq_ok.mp run
    have reserve : needed.val = clReserve c := by
      cases hp : c.phase <;> rw [hp] at hn <;> cases ok_inj hn <;> rfl
    obtain ⟨places, cap, run⟩ := bind_eq_ok.mp run
    rw [fictionet_core.queue.Ring.capacity] at cap
    obtain ⟨rows, view, cap⟩ := bind_eq_ok.mp cap
    have size : places.val = rows.val.length := by rw [← ok_inj cap]; simp
    split at run
    case isFalse small =>
      have := mt (UScalar.le_equiv _ _).mpr small
      exact Or.inl ⟨rows, view, by omega⟩
    obtain ⟨len, used, run⟩ := bind_eq_ok.mp run
    have count : c.outputs.len = len := ok_inj used
    obtain ⟨left, diff, run⟩ := bind_eq_ok.mp run
    split at run
    case isFalse full =>
      have := mt (UScalar.le_equiv _ _).mpr full
      have := sub_val diff
      exact Or.inl ⟨rows, view, by rw [count]; omega⟩
    right
    rw [DhcpEngineClient.limit_eq, bind_ok] at run
    obtain ⟨limit, hl, run⟩ := bind_eq_ok.mp run
    have bound := sub_val hl
    rw [DhcpEngineClient.limit_val] at bound
    split at run
    case isFalse draws =>
      have := mt (UScalar.le_equiv _ _).mpr draws
      left
      scalar_tac
    rw [hl, bind_ok] at run
    have := mt (UScalar.le_equiv _ _).mpr (of_decide_eq_false (ok_inj run))
    right
    scalar_tac

end DhcpEffect
