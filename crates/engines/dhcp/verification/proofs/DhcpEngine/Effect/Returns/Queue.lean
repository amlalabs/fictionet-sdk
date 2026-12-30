import DhcpEngine.Effect.Client.Reached
import DhcpEngine.Effect.Returns.Arenas
import Library

/-! # The DHCP output ring when the two views have unrelated lengths -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

variable {T S : Type} {r : core.convert.AsRef S (Slice (Option T))}
    {m : core.convert.AsMut S (Slice (Option T))}

private theorem position_returns (read : Total r.as_ref) (q : queue.Ring T S) (i : Usize) :
    ∃ pos, queue.Ring.at r m q i = ok pos := by
  obtain ⟨rows, view⟩ := read q.slots
  have left := Library.usize_saturating_sub_val rows.len q.head
  have run : queue.Ring.at r m q i ⦃ fun _ => True ⦄ := by
    simp only [queue.Ring.at, queue.Ring.capacity, view, bind_ok, lift]
    step*
    have := rows.length_ineq
    scalar_tac
  obtain ⟨pos, call, -⟩ := Library.ok_of_spec run
  exact ⟨pos, call⟩

theorem push_returns (read : Total r.as_ref) (write : Total m.as_mut)
    (q : queue.Ring T S) (item : T) : ∃ out, queue.Ring.push r m q item = ok out := by
  obtain ⟨s, view⟩ := read q.slots
  obtain ⟨⟨rows, back⟩, mutate⟩ := write q.slots
  obtain ⟨pos, found⟩ := position_returns (m := m) read q q.len
  have run : queue.Ring.push r m q item ⦃ fun _ => True ⦄ := by
    simp only [queue.Ring.push, queue.Ring.capacity, found, view, mutate, bind_ok, uncurry_apply_pair]
    step*
    subst index_mut_back
    simp
    scalar_tac
  obtain ⟨out, call, -⟩ := Library.ok_of_spec run
  exact ⟨out, call⟩

theorem pop_returns (write : Total m.as_mut) (q : queue.Ring T S) :
    ∃ out, queue.Ring.pop r m q = ok out := by
  obtain ⟨⟨rows, back⟩, mutate⟩ := write q.slots
  have run : queue.Ring.pop r m q ⦃ fun _ => True ⦄ := by
    simp only [queue.Ring.pop, mutate, bind_ok, uncurry_apply_pair, core.option.Option.take,
      DhcpClientTimers.ite_ok]
    step*
  obtain ⟨out, call, -⟩ := Library.ok_of_spec run
  exact ⟨out, call⟩

end DhcpReturns
