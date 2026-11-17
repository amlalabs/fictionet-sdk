import SshCapacity
import SshMemory.KexSteps

namespace SshSpec.Memory

open Ssh SshSpec

/-- Every finite engine execution, including refusals, drains and silent
failures, preserves the exchange bookkeeping invariant. -/
theorem reachable_kex {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : KexOk s := by
  induction reachable with
  | refl => exact initial_kex c
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_kex step ih

theorem count_kex (messages : List Message) :
    messages.countP isKex = messages.countP isKexinit +
      messages.countP isReply + messages.countP isNewkeys := by
  induction messages with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp [List.countP_cons, isKex, isKexinit, isReply, isNewkeys, ih] <;> omega

theorem owedKexinit_le (x : Option Exchange) : owedKexinit x ≤ 1 := by
  cases x with
  | none => decide
  | some x => cases h : x.ownSent <;> simp [owedKexinit, h]

/-- A peer cannot accumulate exchange packets across rekeys. There are
at most three waiting: KEXINIT, KEXDH_REPLY and NEWKEYS. Other transport
messages and the sizes of packet fields require separate bounds. -/
theorem reachable_kex_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) :
    s.transportReady.countP isKex ≤ 3 := by
  obtain ⟨hk, hr, hn, _, _⟩ := reachable_kex reachable
  have := owedKexinit_le s.exchange
  have := owedReply_le s.exchange
  have := owedNewkeys_le s.exchange
  rw [count_kex]
  omega

/-- The service queue never contains an exchange packet. -/
theorem reachable_ready_nonKex {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : s.ready.all nonKex = true :=
  (reachable_kex reachable).2.2.2.2

#print axioms reachable_kex
#print axioms reachable_kex_bound
#print axioms reachable_ready_nonKex

end SshSpec.Memory
