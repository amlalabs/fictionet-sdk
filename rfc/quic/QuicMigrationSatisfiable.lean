import QuicMigration

/-!
# Connection migration can be met, and binds

A server whose client migrates (RFC 9000 9.3): the server receives a
non-probing packet from a new client address, starts path validation of the
new path and of the previously active one, sends a PATH_CHALLENGE on each,
receives the PATH_RESPONSE, resets its congestion controller and RTT
estimator for the new path, and sends its next non-probing packet to the new
address (`migration_satisfiable`). The trace meets at once the trace rules of
`QuicMigration`: `MigrationResponseOk`, `NoEarlyMigration`,
`DisableMigrationOk`, `PreviousPathRevalidated`, `RecoveryResetOnMigration`,
`ConnectionIdPerPath` and `ZeroLengthNoMigration`, and the peer address it
uses follows the highest-numbered non-probing packet
(`PeerAddressFollowsHighest`).

Doing nothing breaks the rule: a server that sees the migration and neither
validates the new path nor moves to it (`ignore_migration_fails`), or that
validates but keeps sending to the old address (`stay_on_old_address_fails`),
does not meet `MigrationResponseOk`.
-/

namespace QuicSpec.MigrationSatisfiable

open QuicSpec QuicSpec.Migration

/-- The server's address, and the client's address before and after it
migrates. -/
def serverAddr : Address := ⟨[10, 0, 0, 1], 443⟩
def clientOld : Address := ⟨[10, 0, 0, 2], 5000⟩
def clientNew : Address := ⟨[10, 0, 0, 3], 6000⟩

/-- The server's path to the client before and after the migration. -/
def oldPath : Path := ⟨serverAddr, clientOld⟩
def newPath : Path := ⟨serverAddr, clientNew⟩

def challengeNew : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]
def challengeOld : Bytes := [8, 7, 6, 5, 4, 3, 2, 1]

/-- The server's trace. The client's connection IDs: `[1]` on the old path,
`[2]` on the new one (9.5). -/
def tr : Trace :=
  [ .received oldPath 0 [.ping],
    .sent oldPath [1] [.ping],
    -- 9.3: a non-probing packet from a new peer address.
    .received newPath 1 [.ping],
    .validationStarted newPath,
    -- 9.3.3: validate the previously active path.
    .validationStarted oldPath,
    .sent newPath [2] [.pathChallenge challengeNew],
    .sent oldPath [1] [.pathChallenge challengeOld],
    .received newPath 2 [.pathResponse challengeNew],
    .validationSucceeded newPath,
    -- 9.4: the host changed, so congestion control and RTT start over.
    .recoveryReset newPath,
    .sent newPath [2] [.ping] ]

/-- The peer address in use before each position. -/
def current (i : Nat) : Address := if i ≤ 2 then clientOld else clientNew

theorem trace_length : tr.length = 11 := rfl


theorem migration_response : MigrationResponseOk current tr := by
  intro i p pn frames h ne np
  rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;> simp [tr] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd rfl ne
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨.inr (.inr ⟨3, by omega, rfl⟩), ?_⟩
    intro k q dcid fs ik hk nk _ _
    rcases k with _|_|_|_|_|_|_|_|_|_|_|k <;> simp [tr] at hk <;> try omega
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      exact absurd (fun f m => by simp at m; subst m; trivial) nk
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      exact absurd (fun f m => by simp at m; subst m; trivial) nk
    · obtain ⟨rfl, rfl, rfl⟩ := hk
      rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact absurd (fun f m => by simp at m; subst m; trivial) np

theorem no_early_migration : NoEarlyMigration oldPath (fun _ => False) tr := by
  intro i p dcid frames h _ ne
  rcases i with _|_|_|_|_|_|_|_|_|_|_|i <;> simp [tr] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ne rfl

theorem disable_migration : DisableMigrationOk true false oldPath tr := by
  intro _ _ e m p hp _
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sentPath] at hp <;> subst hp <;> rfl

theorem previous_revalidated : PreviousPathRevalidated tr 2 oldPath := ⟨4, by omega, rfl⟩

theorem recovery_reset : RecoveryResetOnMigration tr oldPath newPath 8 := fun _ _ => rfl

theorem cid_per_path : ConnectionIdPerPath (fun _ _ => False) tr := by
  intro e₁ m₁ e₂ m₂ p q dcid f₁ f₂ h₁ h₂ _
  subst h₁ h₂
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m₁ m₂
  rcases m₁ with h | h | h | h | h | h | h | h | h | h | h <;> simp at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    rcases m₂ with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp at h' <;>
    obtain ⟨rfl, h', rfl⟩ := h' <;> simp_all [oldPath, newPath]

theorem zero_length : ZeroLengthNoMigration true oldPath tr := by
  intro _ e m p hp
  simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sentPath] at hp <;> subst hp <;> rfl

/-- 9.3: the highest-numbered non-probing packet (packet 1) came from the
new address, which the server uses after it. -/
theorem follows_highest : PeerAddressFollowsHighest [(0, clientOld), (1, clientNew)] clientNew :=
  .inr ⟨1, by simp, by simp⟩

/-- RFC 9000 9, 9.3, 9.3.3, 9.4 and 9.5: the server's handling of the
client's migration meets the migration rules at once. -/
theorem migration_satisfiable :
    MigrationResponseOk current tr ∧ NoEarlyMigration oldPath (fun _ => False) tr ∧
      DisableMigrationOk true false oldPath tr ∧ PreviousPathRevalidated tr 2 oldPath ∧
      RecoveryResetOnMigration tr oldPath newPath 8 ∧
      ConnectionIdPerPath (fun _ _ => False) tr ∧ ZeroLengthNoMigration true oldPath tr ∧
      PeerAddressFollowsHighest [(0, clientOld), (1, clientNew)] clientNew :=
  ⟨migration_response, no_early_migration, disable_migration, previous_revalidated,
    recovery_reset, cid_per_path, zero_length, follows_highest⟩

/-! ## Doing nothing breaks the rule -/

/-- The server sees the migration and does nothing about it. -/
def ignoring : Trace := [.received oldPath 0 [.ping], .received newPath 1 [.ping]]

def ignoringCurrent (_ : Nat) : Address := clientOld

/-- RFC 9000 9 and 9.3: "An endpoint MUST perform path validation (Section
8.2) if it detects any change to a peer's address, unless it has previously
validated that address." A server that ignores the migration breaks the
rule. -/
theorem ignore_migration_fails : ¬ MigrationResponseOk ignoringCurrent ignoring := by
  intro h
  obtain ⟨v, -⟩ := h 1 newPath 1 [.ping] rfl (by simp [newPath, ignoringCurrent, clientNew, clientOld])
    (fun hp => hp .ping (by simp))
  rcases v with ⟨j, lt, hj⟩ | ⟨j, lt, hj, -⟩ | ⟨j, -, hj⟩
  · obtain rfl : j = 0 := by omega
    simp [ignoring] at hj
  · obtain rfl : j = 0 := by omega
    simp [ignoring] at hj
  · rcases j with _ | _ | j <;> simp [ignoring] at hj

/-- The server validates the new path but keeps sending to the old address. -/
def staying : Trace :=
  [.received oldPath 0 [.ping], .received newPath 1 [.ping], .validationStarted newPath,
    .sent oldPath [1] [.ping]]

/-- RFC 9000 9.3: "it MUST send subsequent packets to the new peer address":
sending the next non-probing packet to the old address breaks the rule. -/
theorem stay_on_old_address_fails : ¬ MigrationResponseOk ignoringCurrent staying := by
  intro h
  obtain ⟨-, send⟩ := h 1 newPath 1 [.ping] rfl
    (by simp [newPath, ignoringCurrent, clientNew, clientOld]) (fun hp => hp .ping (by simp))
  have := send 3 oldPath [1] [.ping] (by omega) rfl (fun hp => hp .ping (by simp)) rfl (by
    intro m q pn fs lo hi hm
    obtain rfl : m = 2 := by omega
    simp [staying] at hm)
  simp [oldPath, newPath, clientOld, clientNew] at this

#print axioms migration_satisfiable
#print axioms ignore_migration_fails
#print axioms stay_on_old_address_fails

end QuicSpec.MigrationSatisfiable
